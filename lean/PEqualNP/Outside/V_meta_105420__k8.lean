import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_105420__k8

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.Helpers
  (Ok wiresFrom length_wiresFrom wiresFrom_append wiresFrom_prefix)
open PEqualNP.Library.LRAT PEqualNP.Library.LRAT.LinkN

section WireElimination

variable {n : ℕ}

theorem getD_snoc_ne {α : Type} (L : List α) (S d : α) (j : ℕ) (h : j ≠ L.length) :
    (L ++ [S]).getD j d = L.getD j d := by
  by_cases hj : j < L.length
  · exact List.getD_append _ _ _ _ hj
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

theorem getD_snoc_eq {α : Type} (L : List α) (S d : α) : (L ++ [S]).getD L.length d = S := by
  simp

def gateSupp (L : List (Finset (Fin n))) (g : Gate) : Finset (Fin n) :=
  (g.inputs.map fun a => L.getD a ∅).foldr (· ∪ ·) ∅

theorem mem_foldr_union (l : List ℕ) (F : ℕ → Finset (Fin n)) (i : Fin n) :
    i ∈ (l.map F).foldr (· ∪ ·) ∅ ↔ ∃ a ∈ l, i ∈ F a := by
  induction l with
  | nil => simp
  | cons b l ih => simp [ih]

theorem mem_gateSupp (L : List (Finset (Fin n))) (g : Gate) (i : Fin n) :
    i ∈ gateSupp L g ↔ ∃ a ∈ g.inputs, i ∈ L.getD a ∅ :=
  mem_foldr_union _ _ _

def suppsFrom (gs : List Gate) (L : List (Finset (Fin n))) : List (Finset (Fin n)) :=
  gs.foldl (fun L g => L ++ [gateSupp L g]) L

def inputSupps (n : ℕ) : List (Finset (Fin n)) := List.ofFn fun i : Fin n => {i}

def Agree (x y : Fin n → Bool) (L : List (Finset (Fin n))) (w w' : List Bool) : Prop :=
  L.length = w.length ∧ w.length = w'.length ∧
    ∀ j : ℕ, (∀ i ∈ L.getD j ∅, x i = y i) → w.getD j false = w'.getD j false

theorem agree_wiresFrom (x y : Fin n → Bool) (gs : List Gate) :
    ∀ (L : List (Finset (Fin n))) (w w' : List Bool), Agree x y L w w' →
      Agree x y (suppsFrom gs L) (wiresFrom gs w) (wiresFrom gs w') := by
  induction gs with
  | nil => intro L w w' h; exact h
  | cons g gs ih =>
    intro L w w' h
    obtain ⟨h1, h2, h3⟩ := h
    apply ih (L ++ [gateSupp L g])
      (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
      (w' ++ [g.op.eval (g.inputs.map fun i => w'.getD i false)])
    refine ⟨by simp [h1], by simp [h2], ?_⟩
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq] at hj
      rw [h1, getD_snoc_eq, h2, getD_snoc_eq]
      congr 1
      apply List.map_congr_left
      intro a ha
      exact h3 a (fun i hi => hj i ((mem_gateSupp L g i).2 ⟨a, ha, hi⟩))
    · rw [getD_snoc_ne _ _ _ _ hjl] at hj
      rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
      exact h3 j hj

theorem agree_inputs (x y : Fin n → Bool) :
    Agree x y (inputSupps n) (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp [inputSupps], by simp, ?_⟩
  intro j hj
  by_cases hjn : j < n
  · have hx : x ⟨j, hjn⟩ = y ⟨j, hjn⟩ := hj _ (by simp [inputSupps, hjn])
    simp [hjn, hx]
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

def normGate (g : Gate) : Gate :=
  match g.op with
  | GateOp.not => ⟨GateOp.not, g.inputs.take 1⟩
  | _ => g

theorem normGate_eval (g : Gate) (F : ℕ → Bool) :
    (normGate g).op.eval ((normGate g).inputs.map F) = g.op.eval (g.inputs.map F) := by
  obtain ⟨op, inputs⟩ := g
  cases op <;> simp only [normGate]
  cases inputs <;> simp [GateOp.eval]

def NOk (g : Gate) : Prop := Ok g ∧ (g.op = GateOp.not → g.inputs.length ≤ 1)

theorem normGate_nok (g : Gate) (h : Ok g) : NOk (normGate g) := by
  obtain ⟨op, inputs⟩ := g
  obtain ⟨hop, hlen⟩ := h
  rcases hop with h | h | h
  · have : op = GateOp.and := h
    subst this; exact ⟨⟨Or.inl rfl, hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.or := h
    subst this; exact ⟨⟨Or.inr (Or.inl rfl), hlen⟩, by simp [normGate]⟩
  · have : op = GateOp.not := h
    subst this
    refine ⟨⟨Or.inr (Or.inr rfl), ?_⟩, fun _ => ?_⟩ <;> simp [normGate] <;> omega

theorem wiresFrom_norm (gs : List Gate) : ∀ w : List Bool,
    wiresFrom (gs.map normGate) w = wiresFrom gs w := by
  induction gs with
  | nil => intro w; rfl
  | cons g gs ih =>
    intro w
    have s1 : wiresFrom ((g :: gs).map normGate) w = wiresFrom (gs.map normGate)
        (w ++ [(normGate g).op.eval ((normGate g).inputs.map fun i => w.getD i false)]) := rfl
    have s2 : wiresFrom (g :: gs) w
        = wiresFrom gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl
    rw [s1, s2, normGate_eval, ih]

inductive Stat : Type
  | const (c : Bool)
  | wire (j : ℕ)

def Stat.val (w : List Bool) : Stat → Bool
  | Stat.const c => c
  | Stat.wire j => w.getD j false

def Stat.Valid (m : ℕ) : Stat → Prop
  | Stat.const _ => True
  | Stat.wire j => j < m

def simpNot (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | Stat.const c :: _ => (none, Stat.const (!c))
  | Stat.wire j :: _ => (some ⟨GateOp.not, [j]⟩, Stat.wire m)

def simpAnd (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const true)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c && d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.wire j else Stat.const false)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.and, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simpOr (m : ℕ) : List Stat → Option Gate × Stat
  | [] => (none, Stat.const false)
  | [Stat.const c] => (none, Stat.const c)
  | [Stat.wire j] => (none, Stat.wire j)
  | [Stat.const c, Stat.const d] => (none, Stat.const (c || d))
  | [Stat.const c, Stat.wire j] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.const c] => (none, bif c then Stat.const true else Stat.wire j)
  | [Stat.wire j, Stat.wire k] => (some ⟨GateOp.or, [j, k]⟩, Stat.wire m)
  | _ => (none, Stat.const false)

def simplify (op : GateOp) (m : ℕ) (ins : List Stat) : Option Gate × Stat :=
  match op with
  | GateOp.and => simpAnd m ins
  | GateOp.or => simpOr m ins
  | GateOp.not => simpNot m ins
  | _ => (none, Stat.const false)

theorem simplify_ok (op : GateOp) (m : ℕ) (ins : List Stat) :
    ∀ g ∈ (simplify op m ins).1, Ok g := by
  intro g hg
  cases op <;> simp only [simplify] at hg
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpAnd] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp [simpOr] at hg <;> (subst hg; simp [Ok])
  · rcases ins with _ | ⟨a, l⟩ <;> (try cases a) <;>
      simp [simpNot] at hg <;> (subst hg; simp [Ok])
  · simp at hg
  · simp at hg

theorem simplify_count (op : GateOp) (m : ℕ) (ins : List Stat)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (hlen : ins.length ≤ 2)
    (hnot : op = GateOp.not → ins.length ≤ 1) (hc : ∃ c, Stat.const c ∈ ins) :
    (simplify op m ins).1 = none := by
  obtain ⟨c, hc⟩ := hc
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpAnd]
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩ <;> (try cases a) <;> (try cases b) <;>
      simp_all [simplify, simpOr]
  · have := hnot rfl
    rcases ins with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> (try cases a) <;> simp_all [simplify, simpNot]

theorem simplify_sound (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not)
    (w : List Bool) (ins : List Stat) (hlen : ins.length ≤ 2)
    (hv : ∀ s ∈ ins, s.Valid w.length) :
    ((simplify op w.length ins).2).Valid (w.length + (simplify op w.length ins).1.toList.length) ∧
    ((simplify op w.length ins).2).val (wiresFrom (simplify op w.length ins).1.toList w)
      = op.eval (ins.map (Stat.val w)) := by
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpAnd, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨d, l⟩⟩⟩
    · simp [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · cases a <;> cases b <;> (try rename_i c e; cases c) <;> (try cases e) <;>
        simp_all [simplify, simpOr, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]
    · simp at hlen
  · rcases ins with _ | ⟨a, l⟩
    · simp [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval]
    · cases a <;> simp_all [simplify, simpNot, Stat.Valid, Stat.val, GateOp.eval, wiresFrom]

def elimStep (n : ℕ) (acc : List Stat × List Gate) (g : Gate) : List Stat × List Gate :=
  (acc.1 ++ [(simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).2],
    acc.2 ++ (simplify g.op (n + acc.2.length)
      (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList)

def elim (n : ℕ) (gs : List Gate) (acc : List Stat × List Gate) : List Stat × List Gate :=
  gs.foldl (elimStep n) acc

theorem getD_snoc_len {α : Type} (L : List α) (S d : α) (k : ℕ) (h : L.length = k) :
    (L ++ [S]).getD k d = S := by
  subst h; simp

theorem elim_getD (n k : ℕ) (d : Stat) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    k < acc.1.length → (elim n gs acc).1.getD k d = acc.1.getD k d := by
  induction gs with
  | nil => intro acc _; rfl
  | cons g gs ih =>
    intro acc hk
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, ih (elimStep n acc g) (by simp [elimStep]; omega)]
    exact getD_snoc_ne _ _ _ _ (by omega)

theorem toList_length_le {α : Type} (o : Option α) : o.toList.length ≤ 1 := by
  cases o <;> simp

theorem elim_ok (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ acc.2, Ok g) → ∀ g ∈ (elim n gs acc).2, Ok g := by
  induction gs with
  | nil => intro acc h; exact h
  | cons g gs ih =>
    intro acc h
    apply ih (elimStep n acc g)
    intro g' hg'
    rcases List.mem_append.1 hg' with h1 | h1
    · exact h g' h1
    · exact simplify_ok _ _ _ g' (by simpa using h1)

theorem elim_len (n : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (elim n gs acc).2.length ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc; simp [elim]
  | cons g gs ih =>
    intro acc
    have h1 := ih (elimStep n acc g)
    have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
      simp only [elimStep, List.length_append]
      have := toList_length_le (simplify g.op (n + acc.2.length)
        (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
      omega
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]; omega

theorem elim_len_lt (n k : ℕ) (gs : List Gate) : ∀ acc : List Stat × List Gate,
    (∀ g ∈ gs, NOk g) → k < acc.1.length → (∃ c, acc.1.getD k (Stat.const false) = Stat.const c) →
    (∃ g ∈ gs, k ∈ g.inputs) → (elim n gs acc).2.length + 1 ≤ acc.2.length + gs.length := by
  induction gs with
  | nil => intro acc _ _ _ h; obtain ⟨g, hg, _⟩ := h; simp at hg
  | cons g gs ih =>
    intro acc hok hk hc hex
    have h3 : elim n (g :: gs) acc = elim n gs (elimStep n acc g) := rfl
    rw [h3, List.length_cons]
    by_cases hkg : k ∈ g.inputs
    · obtain ⟨c, hc⟩ := hc
      have hnok := hok g List.mem_cons_self
      have hnone : (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1 = none := by
        apply simplify_count
        · exact hnok.1.1
        · simpa using hnok.1.2
        · intro h; simpa using hnok.2 h
        · exact ⟨c, List.mem_map.2 ⟨k, hkg, hc⟩⟩
      have h2 : (elimStep n acc g).2.length = acc.2.length := by
        show (acc.2 ++ (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1.toList).length = _
        rw [hnone]; simp
      have := elim_len n gs (elimStep n acc g)
      omega
    · have hex' : ∃ g' ∈ gs, k ∈ g'.inputs := by
        obtain ⟨g', hg', hk'⟩ := hex
        rcases List.mem_cons.1 hg' with rfl | h
        · exact absurd hk' hkg
        · exact ⟨g', h, hk'⟩
      have h1 := ih (elimStep n acc g) (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
        (by simp [elimStep]; omega)
        (by
          obtain ⟨c, hc⟩ := hc
          refine ⟨c, ?_⟩
          simp only [elimStep]
          rw [getD_snoc_ne _ _ _ _ (by omega)]; exact hc)
        hex'
      have h2 : (elimStep n acc g).2.length ≤ acc.2.length + 1 := by
        simp only [elimStep, List.length_append]
        have := toList_length_le (simplify g.op (n + acc.2.length)
          (g.inputs.map fun i => acc.1.getD i (Stat.const false))).1
        omega
      omega

theorem Stat.valid_mono {m m' : ℕ} (h : m ≤ m') : ∀ s : Stat, s.Valid m → s.Valid m'
  | Stat.const _, _ => trivial
  | Stat.wire _, hj => lt_of_lt_of_le hj h

theorem Stat.val_append (w t : List Bool) : ∀ s : Stat, s.Valid w.length →
    s.val (w ++ t) = s.val w
  | Stat.const _, _ => rfl
  | Stat.wire _, hj => List.getD_append _ _ _ _ hj

def Inv (n : ℕ) (y : List Bool) (w : List Bool) (acc : List Stat × List Gate) : Prop :=
  acc.1.length = w.length ∧ ∀ i : ℕ,
    (acc.1.getD i (Stat.const false)).Valid (n + acc.2.length) ∧
    (acc.1.getD i (Stat.const false)).val (wiresFrom acc.2 y) = w.getD i false

theorem inv_elim (n : ℕ) (y : List Bool) (hy : y.length = n) (gs : List Gate) :
    ∀ (w : List Bool) (acc : List Stat × List Gate), (∀ g ∈ gs, Ok g) → Inv n y w acc →
      Inv n y (wiresFrom gs w) (elim n gs acc) := by
  induction gs with
  | nil => intro w acc _ h; exact h
  | cons g gs ih =>
    intro w acc hok h
    apply ih (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) (elimStep n acc g)
      (fun g' hg' => hok g' (List.mem_cons_of_mem _ hg'))
    obtain ⟨hl, hi⟩ := h
    set w' := wiresFrom acc.2 y with hw'
    have lw' : w'.length = n + acc.2.length := by rw [hw', length_wiresFrom, hy]
    set ins := g.inputs.map fun i => acc.1.getD i (Stat.const false) with hins
    have hgok := hok g List.mem_cons_self
    have hs := simplify_sound g.op hgok.1 w' ins (by simpa [hins] using hgok.2)
      (by
        intro s hs
        obtain ⟨a, _, rfl⟩ := List.mem_map.1 hs
        rw [lw']; exact (hi a).1)
    rw [lw'] at hs
    set r := simplify g.op (n + acc.2.length) ins with hr
    have hvals : ins.map (Stat.val w') = g.inputs.map fun i => w.getD i false := by
      rw [hins, List.map_map]
      apply List.map_congr_left
      intro a _
      exact (hi a).2
    have hnew : wiresFrom (acc.2 ++ r.1.toList) y = wiresFrom r.1.toList w' := by
      rw [wiresFrom_append]
    obtain ⟨t, ht, htl⟩ := wiresFrom_prefix r.1.toList w'
    refine ⟨by simp [elimStep, hl], ?_⟩
    intro i
    show ((acc.1 ++ [r.2]).getD i (Stat.const false)).Valid (n + (acc.2 ++ r.1.toList).length) ∧
      ((acc.1 ++ [r.2]).getD i (Stat.const false)).val (wiresFrom (acc.2 ++ r.1.toList) y) = _
    rw [hnew, List.length_append, ← Nat.add_assoc]
    by_cases hil : i = acc.1.length
    · subst hil
      rw [getD_snoc_eq, hl, getD_snoc_eq]
      exact ⟨hs.1, by rw [hs.2, hvals]⟩
    · rw [getD_snoc_ne _ _ _ _ hil, getD_snoc_ne _ _ _ _ (by omega)]
      refine ⟨Stat.valid_mono (by omega) _ (hi i).1, ?_⟩
      rw [ht, Stat.val_append _ _ _ (by rw [lw']; exact (hi i).1)]
      exact (hi i).2

def initStats (n : ℕ) (b : Bool) : List Stat :=
  List.ofFn (fun i : Fin n => Stat.wire i) ++ [Stat.const b]

theorem inv_init (n : ℕ) (b : Bool) (y : Fin n → Bool) :
    Inv n (List.ofFn y) (List.ofFn y ++ [b]) (initStats n b, []) := by
  refine ⟨by simp [initStats], ?_⟩
  intro i
  have l1 : (List.ofFn (fun i : Fin n => Stat.wire i)).length = n := by simp
  have l2 : (List.ofFn y).length = n := by simp
  by_cases hin : i = n
  · subst hin
    simp only [initStats]
    rw [getD_snoc_len _ _ _ _ l1, getD_snoc_len _ _ _ _ l2]
    exact ⟨trivial, rfl⟩
  · simp only [initStats]
    rw [getD_snoc_ne _ _ _ _ (by omega), getD_snoc_ne _ _ _ _ (by omega)]
    by_cases hlt : i < n
    · simp [hlt, Stat.Valid, Stat.val, wiresFrom]
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      exact ⟨trivial, rfl⟩

theorem ofFn_snoc (n : ℕ) (y : Fin n → Bool) (b : Bool) :
    List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool) = List.ofFn y ++ [b] := by
  rw [List.ofFn_succ']
  simp

theorem supp_noread (n : ℕ) (gs : List Gate) : ∀ L : List (Finset (Fin (n + 1))),
    (∀ g ∈ gs, n ∉ g.inputs) → (∀ j : ℕ, j ≠ n → Fin.last n ∉ L.getD j ∅) →
    ∀ j : ℕ, j ≠ n → Fin.last n ∉ (suppsFrom gs L).getD j ∅ := by
  induction gs with
  | nil => intro L _ h; exact h
  | cons g gs ih =>
    intro L hno h
    apply ih (L ++ [gateSupp L g]) (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))
    intro j hj
    by_cases hjl : j = L.length
    · subst hjl
      rw [getD_snoc_eq]
      intro hmem
      obtain ⟨a, ha, hia⟩ := (mem_gateSupp L g _).1 hmem
      exact h a (fun e => hno g List.mem_cons_self (e ▸ ha)) hia
    · rw [getD_snoc_ne _ _ _ _ hjl]; exact h j hj

theorem inputSupps_getD (m j : ℕ) (h : j < m) :
    (inputSupps m).getD j ∅ = {⟨j, h⟩} := by
  simp [inputSupps, h]

theorem inputSupps_noread (n : ℕ) : ∀ j : ℕ, j ≠ n →
    Fin.last n ∉ (inputSupps (n + 1)).getD j ∅ := by
  intro j hj
  by_cases hlt : j < n + 1
  · have e : (inputSupps (n + 1)).getD j ∅ = {⟨j, hlt⟩} := inputSupps_getD (n + 1) j hlt
    rw [e, Finset.mem_singleton]
    intro e'
    exact hj (by have := congrArg Fin.val e'; simpa using this.symm)
  · rw [List.getD_eq_default _ _ (by simp [inputSupps]; omega)]; simp

theorem gate_elim (n : ℕ) (f : (Fin (n + 1) → Bool) → Bool) (b : Bool) (s : ℕ)
    (hdep : ∃ x : Fin (n + 1) → Bool, f (Function.update x (Fin.last n) (!x (Fin.last n))) ≠ f x)
    (hnc : ∃ y y' : Fin n → Bool, f (Fin.snoc y b) ≠ f (Fin.snoc y' b))
    (h : HasCircuitSize (n + 1) f (s + 1)) :
    HasCircuitSize n (fun y : Fin n → Bool => f (Fin.snoc y b)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := h
  have hsz' : C.gates.length ≤ s + 1 := hsz
  set gs := C.gates.map normGate with hgs
  have hnok : ∀ g ∈ gs, NOk g := by
    intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact normGate_nok g0 (ok g0 hg0)
  have hevg : ∀ x : Fin (n + 1) → Bool, (wiresFrom gs (List.ofFn x)).getD C.output false = f x := by
    intro x
    rw [hgs, wiresFrom_norm, ← hev x]; rfl
  set acc := elim n gs (initStats n b, []) with hacc
  have hinv : ∀ y : Fin n → Bool,
      Inv n (List.ofFn y) (wiresFrom gs (List.ofFn (Fin.snoc y b : Fin (n + 1) → Bool))) acc := by
    intro y
    rw [ofFn_snoc]
    exact inv_elim n _ (by simp) gs _ _ (fun g hg => (hnok g hg).1) (inv_init n b y)
  have hval : ∀ y : Fin n → Bool,
      (acc.1.getD C.output (Stat.const false)).val (wiresFrom acc.2 (List.ofFn y))
        = f (Fin.snoc y b) := by
    intro y
    rw [((hinv y).2 C.output).2, hevg]
  have hvalid : (acc.1.getD C.output (Stat.const false)).Valid (n + acc.2.length) := by
    obtain ⟨y, _, _⟩ := hnc
    exact ((hinv y).2 C.output).1
  cases hst : acc.1.getD C.output (Stat.const false) with
  | const c =>
    exfalso
    obtain ⟨y, y', hne⟩ := hnc
    apply hne
    rw [← hval y, ← hval y', hst]; rfl
  | wire j =>
    have hlen : acc.2.length ≤ s := by
      by_cases hread : ∃ g ∈ gs, n ∈ g.inputs
      · have := elim_len_lt n n gs (initStats n b, []) hnok (by simp [initStats])
          ⟨b, getD_snoc_len _ _ _ _ (by simp)⟩ hread
        rw [← hacc] at this
        have hl : gs.length = C.gates.length := by simp [hgs]
        simp only [List.length_nil, zero_add] at this
        omega
      · exfalso
        push Not at hread
        have hout : C.output ≠ n := by
          intro e
          rw [e, hacc, elim_getD n n _ gs _ (by simp [initStats])] at hst
          have hb : (initStats n b).getD n (Stat.const false) = Stat.const b :=
            getD_snoc_len _ _ _ _ (by simp)
          rw [show ((initStats n b, ([] : List Gate))).1 = initStats n b from rfl, hb] at hst
          cases hst
        obtain ⟨x, hx⟩ := hdep
        apply hx
        have hns := supp_noread n gs (inputSupps (n + 1)) hread (inputSupps_noread n) C.output hout
        have hag := (agree_wiresFrom (Function.update x (Fin.last n) (!x (Fin.last n))) x gs _ _ _
          (agree_inputs _ _)).2.2 C.output (by
            intro k hk
            have : k ≠ Fin.last n := fun e => hns (e ▸ hk)
            simp [Function.update_of_ne this])
        rw [← hevg, ← hevg]
        exact hag
    refine ⟨⟨acc.2, j⟩, elim_ok n gs _ (by simp), hlen, ?_⟩
    intro y
    have := hval y
    rw [hst] at this
    exact this

def wmap (n m : ℕ) (π : Fin n → Fin m) (w : ℕ) : ℕ :=
  if h : w < n then (π ⟨w, h⟩ : ℕ) else w - n + m

def relGate (n m : ℕ) (π : Fin n → Fin m) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (wmap n m π)⟩

def relabel (n m : ℕ) (π : Fin n → Fin m) (C : Circuit) : Circuit :=
  ⟨C.gates.map (relGate n m π), wmap n m π C.output⟩

def step (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def Rel (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) : Prop :=
  n ≤ W.length ∧ W'.length + n = W.length + m ∧
    ∀ w : ℕ, W'.getD (wmap n m π w) false = W.getD w false

theorem rel_step (n m : ℕ) (π : Fin n → Fin m) (W W' : List Bool) (g : Gate)
    (h : Rel n m π W W') : Rel n m π (step W g) (step W' (relGate n m π g)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hv : (relGate n m π g).op.eval
      ((relGate n m π g).inputs.map fun i => W'.getD i false)
      = g.op.eval (g.inputs.map fun i => W.getD i false) := by
    simp only [relGate, List.map_map]
    congr 1
    apply List.map_congr_left
    intro a _
    exact h3 a
  refine ⟨by simp [step]; omega, by simp [step]; omega, ?_⟩
  intro w
  simp only [step, hv]
  rcases Nat.lt_trichotomy w W.length with hw | hw | hw
  · have hlt : wmap n m π w < W'.length := by
      unfold wmap
      split
      · have := (π ⟨w, by assumption⟩).2; omega
      · omega
    rw [List.getD_append _ _ _ _ hlt, List.getD_append _ _ _ _ hw]
    exact h3 w
  · have he : wmap n m π w = W'.length := by
      unfold wmap
      split
      · omega
      · omega
    rw [he, hw, getD_snoc_eq, getD_snoc_eq]
  · have hge : W'.length + 1 ≤ wmap n m π w := by
      unfold wmap
      split
      · omega
      · omega
    rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]

theorem rel_fold (n m : ℕ) (π : Fin n → Fin m) (gs : List Gate) :
    ∀ W W' : List Bool, Rel n m π W W' →
      Rel n m π (gs.foldl step W) ((gs.map (relGate n m π)).foldl step W') := by
  induction gs with
  | nil => intro W W' h; exact h
  | cons g gs ih =>
    intro W W' h
    exact ih _ _ (rel_step n m π W W' g h)

theorem rel_init (n m : ℕ) (π : Fin n → Fin m) (x : Fin m → Bool) :
    Rel n m π (List.ofFn (x ∘ π)) (List.ofFn x) := by
  refine ⟨by simp, by simp; omega, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    rw [List.getD_eq_getElem _ _ (by simp), List.getD_eq_getElem _ _ (by simpa using hw)]
    simp
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp; omega)]

theorem relabel_size {n m : ℕ} (π : Fin n → Fin m) (h : (Fin n → Bool) → Bool) (s : ℕ)
    (hc : HasCircuitSize n h s) : HasCircuitSize m (fun x => h (x ∘ π)) s := by
  obtain ⟨C, ok, hsz, hev⟩ := hc
  refine ⟨relabel n m π C, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
    exact ⟨(ok g0 hg0).1, by simpa [relGate] using (ok g0 hg0).2⟩
  · simpa [relabel, Circuit.size] using hsz
  · intro x
    show _ = h (x ∘ π)
    rw [← hev (x ∘ π)]
    have := (rel_fold n m π C.gates _ _ (rel_init n m π x)).2.2 C.output
    exact this

end WireElimination

private def target (x : Fin 7 → Bool) : Bool :=
  (18446744069414584316 * 2 ^ 64 + 18446744056529682432 : ℕ).testBit (tableIndex x)

private def witness : Circuit :=
  ⟨[⟨.or, [1, 2]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [7, 8]⟩,
    ⟨.or, [5, 6]⟩, ⟨.and, [9, 10]⟩, ⟨.and, [5, 6]⟩,
    ⟨.and, [0, 12]⟩, ⟨.or, [11, 13]⟩], 14⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem upper : HasCircuitSize 7 target 8 := by
  exact ⟨witness, by simp [witness, FanInTwo], by decide, by decide⟩

private def inputOrder : Fin 7 → Fin 7 := ![0, 1, 4, 5, 6, 2, 3]

private def reordered (x : Fin 7 → Bool) : Bool := target (x ∘ inputOrder)

private def withoutLast (f : (Fin (n + 1) → Bool) → Bool) (x : Fin n → Bool) : Bool :=
  f (Fin.snoc x false)

private def restricted6 : (Fin 6 → Bool) → Bool := withoutLast reordered

private def restricted5 : (Fin 5 → Bool) → Bool := withoutLast restricted6

private def restricted4 : (Fin 4 → Bool) → Bool := withoutLast restricted5

private def coreFn (x : Fin 4 → Bool) : Bool := (60608 : ℕ).testBit (tableIndex x)

private theorem restricted_eq_core : restricted4 = coreFn := by
  funext x
  revert x
  decide

private def rows : List ℕ := [0, 3, 5, 6, 9, 10, 12, 13, 15]

private def formula : List (List ℕ) := enc2 4 4 (rowFun 4 coreFn) rows

private def keyWords : List ℕ := [
  [
    1158564202586054665, 1637128848359304208, 1434396969065045302, 1417657516971133179,
    1873497675841126607, 1497863942374949306, 1153454024344202701, 1469299378615927192,
    1572108114191540296, 1263551418886207936, 1265630242547255364, 1230608598835906175,
    1152921923615776018, 1928666982148098431, 1696847339994681344, 1527088967758543872,
    1329687789981779335, 1288420920257413351, 1688850601681251717, 1153213975201543562,
    1412107576046630189, 1153277925689131236, 1152921504719302656, 1426847868091184204,
    1654587111921156547, 1152921505072777366, 1477513894225248256, 1398887988447936512,
    1153605401063878969, 1622018378277322752, 1686887457494138880, 1152921505040115332,
    1437951202410763264, 1316302488970312704, 1453599524031917202, 1152921784051302400,
    1153204106364497500, 1834091228493250560, 1152921842870262815, 1813953807863326081,
    1152921778411341863, 1884796691394068480, 1152921504607161367, 1887028035146744195,
    1152921504607065088, 1153010565129437184, 1152921921218674688, 1443404226079227999,
    1464795778802253824, 1153268950558178682, 1807069677211801152, 1152921505215021425,
    1152922170327154835, 1310090588648898728, 1153412124748284362, 1152921792806912000,
    1798691072574642452, 1243093649349738046, 1466449540104156252, 1429893136166944768,
    1153068245385896960, 1932494205611934121, 1923153589120226304, 1153168895164547354,
    1595400167995998434, 1428766982028656842, 1822831949260695552, 1153580478845507156,
    1707990621841965489, 1153365707304816307, 1153057454972469248, 1914496164995152546,
    1152922139188422835, 1152921719355741557, 1481684712270331904, 1405123740869732352,
    1153477966656894976, 1482810587481112576, 1153389896560455680, 1153642832553304064,
    1153473802579278141, 1152922131672716448, 1153652679839318466, 1152922096811114536,
    1177286283920146432, 1152921965242717184, 1152952985099699200, 1153600504576606755,
    1152922166082142796, 1152921505195098112, 1152921504658892427, 1927100835863462443,
    1152921504606846993, 1152921504606846976, 1545118994818662484, 1915185984999260160,
    1152921504974897152, 1152921561515163648, 1500824575821403730, 1726004557190071655
  ],
  [
    1485713987520692289, 1153385699609118210, 1153085622130666637, 1875110428544073728,
    1153185790425659999, 1153163559620182532, 1715061117958946419, 1153239522726641664,
    1900821517970070528, 1414585480808235008, 1153200887033758305, 1153117420621136387,
    1152946263108705635, 1153292133739790831, 1301540827033907200, 1902956780781115450,
    1152922030740582623, 1474928878402142208, 1153451469927741559, 1679842661009375391,
    1415256183186045407, 1152921504607022254, 1459166279268137158, 1674589194651959296,
    1601029667530601755, 1153295709662415030, 1531224193281120784, 1153646082769785910,
    1153008420933075243, 1153104104068385792, 1841522547778126132, 1153138196615266604,
    1620239291013660672, 1594274268291531066, 1153315269465079808, 1889305323374641152,
    1524468474169000248, 1153556321781529762, 1698982959920447488, 1152950656697406502,
    1152958920288894976, 1275644594452844544, 1153153501560355875, 1283525893800676402,
    1300414392523816960, 1153151302537150493, 1204712900321665086, 1349953988526604288,
    1152921504607074573, 1276770494359578709, 1153059038242537472, 1268889195309432832,
    1742238315428992532, 1153513041862590986, 1153514141374218761, 1737857292537168392,
    1762033354208706560, 1763159254115549184, 1152921504606846976, 1765411053929234975,
    1153520738443984896, 1154062191489512982, 1156305940614554644, 1787421077694594063,
    1756992093395890740, 1219474407900056089, 1782479873090179091, 1643103078350108746,
    1647671433350195352, 1152921504607226296, 1626156989690400768, 1364809637380085964,
    1152921713206648035, 1869692035672309760, 1719951184636802726, 1676035731509207198,
    1642213377114052218, 1152921504606847336, 1771041141873967104, 1153533428501578281,
    1152921504606846976, 1790181400561844224, 1180571536140591671, 1152921504606846976,
    1486809525766848512, 1607026404628030828, 1369456026046673385, 1315051463196820946,
    1153277306366802125, 1581443477602186240, 1152922149925683383, 1153581211583513178,
    1152921504606846976, 1152921994233118720, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504607055174, 1152921504606846976, 1152921505333510144
  ],
  [
    1549740748629344256, 1152921504606847623, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606847388, 1152921504606846976, 1701234759239204864,
    1152921504606846976, 1373011846650396672, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1604548534235824128, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504607533729, 1919070732004884480,
    1152921504606847645, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1152921504606846976, 1152921504606846976,
    1152921504606846976, 1152921504606846976, 1048576
  ]
].flatten

private def proofChunk0 : List ℕ := [
  63811308373269173, 45207788559862279, 38883230250718749, 45290346442928652,
  63775350173712494, 36046887725019663, 50705230862518046, 42340313812971580,
  45146125821319950, 45422434567849512, 70849686025869831, 48220183764943382,
  36034752029966267, 52552345912728245, 43544334973284352, 45489340834382769,
  63758531813026315, 45141553375633946, 36037019789483560, 52886631823262214,
  45304532830269440, 45577301764604867, 63758531813057040, 45141553451141663,
  69934774265906728, 52657089034954752, 45162863200678412, 68998687909499043,
  37316695189680129, 61788440710687149, 45672933631064610, 38861424223660455,
  36085164212025426, 45352875400130724, 70849686029482665, 45167424489490859,
  43650684281704611, 36062487784012294, 43576473688547102, 45734669501430053,
  43510228096992717, 36082939548993569, 43401156357048484, 48048821385373809,
  45246512707405703, 38900785539478453, 45356377247144458, 68998686818972329,
  37316695189680129, 61857804432517549, 36841690630076970, 38913941967059105,
  39621202756857881, 45387927668425125, 45253057516144519, 38900785535282102,
  40395380782619146, 48189775387635538, 45831330037559297, 48119423806282417,
  45376099778378246, 61911707333520043, 37701420839739952, 57104451336411297,
  39638812377028751, 40391746840201639, 45914568425209967, 69933509372533029,
  45387842675814962, 36034726297968519, 45211328339261972, 47978746460873397,
  46027027997084214, 48154712348936877, 47117310712703405, 42505901320671860,
  42698752380862830, 36362011404401158, 42643590484433271, 42665528020688959,
  69933509371987327, 42367423228410374, 47062811159657079, 37142578035153329,
  46073937476035091, 45304803300073995, 45234088886438462, 36044451165546500,
  46144364174931968, 40729012771591447, 36222337590782387, 54467546920796422,
  49909068370850086, 45234088759063311, 43699050314758144, 40764858577038615,
  41200968469059764, 40692874908089369, 45216421471369227, 36044451165554692
]

private def proofChunk1 : List ℕ := [
  41236144268539904, 36083120894491927, 42423807272566792, 40727681323055369,
  51957599797559307, 36036416762538881, 46165152994916600, 56190997448640621,
  41281165313438273, 56739769858219140, 42453116138518828, 47062810085781875,
  43598858778028463, 36152053047585401, 45198887283619840, 49787666190858617,
  41348441696674043, 59466153495880480, 45427519138048253, 45317739749882381,
  36169561034766639, 40729694714822664, 41396674153171307, 42625945894410509,
  45247104314536465, 48171966356892598, 42486083822152205, 59061944333931809,
  36437912267549040, 51934766823800996, 39238298298079346, 40693845587771505,
  43789253213698343, 50000793935907871, 41351586208352560, 37913729773968525,
  45344917664905225, 58954018185903902, 39670439710586880, 36190811788256014,
  41449502560755720, 40693390304193554, 42664169350650111, 38004501790306936,
  47274661570977792, 37142578035153329, 51634031938992487, 56209611858362368,
  41500886763348177, 51829751576283245, 37983659975489648, 39222932276500844,
  43611106971326571, 36036416762548595, 43849581808810232, 37948982856887430,
  38006905902039049, 42468491634148215, 37912720595076219, 45338782916110649,
  45282288687890206, 52992203836908478, 45237733091590673, 70849689990028213,
  40394915973534226, 59466152312608879, 36433477478414336, 57211052211155108,
  41563120960528640, 51934766823801728, 45466087032514662, 47097007680644509,
  42420199316765254, 52092675629103481, 40507615163939175, 42559201851831171,
  43636413352515795, 59289491059276149, 42530167561669037, 37928830870333709,
  39786044553722169, 36120592470500131, 41649922054819848, 40729751505836295,
  49792862636589067, 45374809143510814, 36152045421980980, 41667506303179061,
  45194394680500233, 36044451161399561, 40491064109340691, 54380109972398085,
  38913994184032627, 49788182270590979, 45370411021038096, 43721076372445439,
  45282553204703757, 68086296606517696, 45233249168955392, 36578683524245942
]

private def proofChunk2 : List ℕ := [
  51829802415442355, 37983659973903229, 43813546548590806, 56404357109330714,
  41254613867038971, 45247138153646187, 68086298763111193, 45234090982545408,
  45303641586825751, 40640251900229637, 41238411960387358, 54362501697897751,
  45233282602254347, 36028804661522700, 40729012771590415, 61708437327398923,
  52552343662156206, 45178136100188684, 48083302015377841, 46323844668275271,
  43545694828595623, 39814716801228803, 50932137762771369, 56386686767432002,
  42616000756843340, 41184262052905072, 42595743433908603, 36190366986364978,
  56541728890572906, 36295867586279640, 36029765044128186, 46413625777994260,
  47132673097734771, 43597114186258795, 43548728597938959, 52869032760597425,
  36549269901904392, 57438733024171189, 40588773470066872, 43507719835492773,
  51847368178270218, 36029760662178948, 37351398241458469, 56648434148780399,
  36295850595174842, 45387840465127866, 47098158732158855, 42420200461810037,
  49968681446287811, 39309954733048596, 40657685293282333, 41396708139616506,
  36108170250180877, 36035526242873614, 46445648539039993, 54364948716863497,
  36224623658424575, 45248485956221463, 43540662251966467, 48171958521021361,
  36617570523918860, 68100756082828729, 39838605506549779, 37946805459539079,
  36933721169022985, 62047783787527051, 38079953331671155, 59146204155611930,
  39903622727291099, 38002293798402575, 37983659975500689, 36971259973861699,
  45511063055485037, 46478557980487016, 46219794761030207, 36262505878792789,
  36174089614916124, 36062050559983886, 41608742583670611, 39321293669660996,
  40694636057993539, 36224623671007557, 45232742355613958, 36578684203723352,
  50127312439806493, 52657084672528384, 45184956533418507, 57227635339635121,
  37024413507766306, 43437333894664621, 36648175348300036, 59271744959041963,
  52552343660533925, 45343217479944619, 59466152313506760, 37827711640074698,
  57211056803976397, 46626278218231833, 49966999992982286, 41440782984423677
]

private def proofChunk3 : List ℕ := [
  54703317100100112, 40729158825697280, 44141055276763462, 60397662054144269,
  36030214602105645, 37831517272889866, 50701252140518605, 42714353293265159,
  55276263685765177, 40675841337928142, 41676465603021117, 50124819572332809,
  52552343660533925, 38589954842790408, 43436079780757929, 46701003013953678,
  45305095357619236, 42680921044851145, 36189739171078411, 36057833228794314,
  41746274910744403, 45585024217663502, 60381015885292592, 40712012221475360,
  40764851086003062, 42645709581733919, 36028826199075249, 45272857329883658,
  52992203870467005, 41187029154677265, 54892843604885883, 36062050560539233,
  60381014932879187, 36469108497852418, 57422687034905774, 37833723435423955,
  43580521117191373, 38565688646637710, 43543900648147367, 39238186677661706,
  51934765494300785, 41578179313031380, 42524008923386773, 43631775402662319,
  56719374039415157, 41289798503393582, 42644379998898283, 52745874887211382,
  45360938536006158, 62135954886437554, 36322968151556122, 51826989979571082,
  39293367517196362, 42591963853538452, 36295850595162329, 36185186493290953,
  42647231056822272, 41731415427642439, 41607789059651584, 47166059984041988,
  69933509374155128, 45305808342555143, 61188897401371587, 36089390849915334,
  44087922818980000, 57280657298153901, 37234576329802939, 50894472652862544,
  36152432186734814, 36035672376625611, 45590571068236159, 41640705501790668,
  40729751505836295, 36084313812920781, 36037964271224996, 45167415895372300,
  59163961748641955, 38076416035182740, 38826380632417467, 42558684920088844,
  40391662930516864, 56404367238168687, 46760967021033689, 43839805380991089,
  42505921830307219, 46780879506243697, 42487949442873971, 39779145345636817,
  43894130338599715, 45282288675115167, 52745878931276734, 45193736150684178,
  57456608682281393, 42805389441777748, 43541657584636329, 36437035284511106,
  38809773096849839, 48220182422577527, 52552344345264059, 36085275936789010
]

private def proofChunk4 : List ℕ := [
  49807290152329376, 37533986357753895, 43564148210346526, 52552343663534193,
  46801083599522312, 43401156357048999, 39234226503891149, 43523155939264943,
  38020392074175077, 45217847412000188, 38900785564648363, 39838563119772172,
  51616208914910343, 36722736266744422, 62153422800108978, 36751459778652609,
  57333914259167391, 42385471150323894, 38935177133769499, 53062581200381952,
  38906769579599974, 50107854473088799, 36028857200503161, 54891571842189583,
  38934746532683784, 52552343661293996, 45325702615904780, 42698754197832644,
  39751151165730841, 43401147880684739, 38583298142578801, 43593524709116329,
  40498183702032650, 52092674295374723, 42347563299097018, 42559201868611951,
  49785924271945743, 68099867604103168, 36040241040103443, 40695206173892879,
  36171795505617060, 40728105497264136, 42487878123022789, 68081828724179739,
  52657080733338027, 45288216156403960, 40764887647415230, 46929647975807190,
  61801634178531851, 39873789879379988, 37893646506372239, 36833149973190707,
  54712990452288706, 36226814435678538, 41553269226780936, 49964595117974618,
  41608373200377856, 42864049198926014, 43611064919402815, 46131697512796474,
  69003446381635638, 41872161543029528, 41746277116965181, 36152468110956549,
  55468657988245560, 36983783942133984, 41693517700950335, 46133963035341026,
  55451154527670326, 36152432186747213, 36983708122243504, 50250176045693789,
  46320346115655506, 43593943845840898, 41643578078624059, 36152467440408966,
  55609919424047160, 36101923569539224, 46180944767596860, 37388394743669007,
  47082122191800751, 37524136550751635, 42521959242415226, 43842966980897040,
  47247280000598456, 50894689608995243, 36044899233162008, 45307998345452042,
  38900785539478467, 40397588437772811, 38934610272921711, 36082939635046465,
  51809225990566048, 38140795977220249, 51967461213432441, 36617164940007645,
  61696109440968121, 37878752740096039, 41643575817970245, 36069006562154617
]

private def proofChunk5 : List ℕ := [
  41587966762271045, 39011369485492323, 60028570986263105, 36262505343623290,
  60274202325973570, 39044431711180954, 42664848383638934, 37850808259399689,
  42627203062201491, 38195823679076570, 43611159601486197, 42611505976018063,
  42487003493246976, 36085361801926873, 45359556676110858, 59146206336964608,
  38971219909378322, 43839996113230353, 36031117417538584, 36224588447234297,
  38826883881861369, 42664848374874112, 38002980641001481, 45159144886197637,
  48171962019436707, 42389918638635256, 38808388859127973, 40047486335567942,
  42610413937903725, 42629758472948047, 68099506796989592, 36246887925303468,
  45370412153962503, 38925359552496076, 44015718223777795, 52886629555435633,
  45255419783684624, 48171966356892598, 36894535758633253, 43611227464897722,
  36757945248022652, 57562358117094860, 36322968150550915, 43473612539292554,
  37562917998905729, 56667262233099468, 41520730732808663, 42559562620242293,
  46939182245591493, 51075450693146451, 36064488219937390, 43575993314603333,
  45517961482293258, 36978835434759528, 42945233958414798, 41679987476980029,
  38829845857835273, 36029760662696790, 44443791228006926, 42664855773265979,
  40421947500531773, 51967456813549676, 42972368373910127, 38812040843960956,
  36029760661060397, 43542062800165557, 52869032760597425, 45353610146318856,
  56420000055976626, 36434836220805286, 57227630981683631, 36531763604736033,
  43402142459747521, 40610436286851331, 36155019300972967, 37085264707670026,
  49979661559617311, 36029707591419939, 36191069495236879, 36855646978316362,
  57316333310313919, 42492116496756852, 45159142046545038, 52886633519601827,
  38950054426677778, 69014764575978624, 45516010468026370, 43562221863578984,
  36082993200502801, 62030440684390560, 36968965428996116, 44437939706501229,
  38864296559077803, 45237629599350896, 57438731968211893, 38906674339498018,
  49979661559617311, 36246724147742755, 36120633146343431, 36169561619319243
]

private def proofChunk6 : List ℕ := [
  50813486774733120, 36069006561511250, 59974653061542213, 38116400524593209,
  41571260504992857, 44455979777648739, 41641170644281919, 37878734360025240,
  46267562316538437, 68081832118081729, 59466152312608768, 36249113591314432,
  36117599775694855, 49915757744637960, 36239910893536025, 45269281725759495,
  42489666073068000, 51073804709534238, 70849686029267108, 45167458852901394,
  52869032743622819, 36291193756022807, 46145912539486793, 40941991664683234,
  37085988480117317, 38993863183976844, 49965153220002896, 43022551078232523,
  38826707079394145, 36531729221353475, 51035124220871873, 47033467323703691,
  50722922877096724, 45201044692676629, 59307094726381572, 43861832154769891,
  45282555360856593, 41449442723281192, 45223112656661522, 41240595632488978,
  41236352595491343, 36044447902365964, 36372258893625344, 50315830928382483,
  43738668959025158, 40658200609531159, 36224605648079158, 36044447913896189,
  43578037099334001, 36044897968069454, 45167304213617162, 60381014932877475,
  45599453054904322, 57333265761157285, 36082939582548005, 68088745404213551,
  53062581124878336, 36029751542778376, 36187182730207503, 36468661850499325,
  43543766581327022, 38526915023974777, 43471530432367011, 36179637328234641,
  49806023115952132, 41571307050742026, 37912720515169173, 43401477787707762,
  45255221785395364, 57212005904300982, 36892197238724992, 38917532656081055,
  52992203815737344, 42847316386060807, 38826676829875401, 36030207542943747,
  45167372941502987, 57476992589111459, 36082939632879650, 45247103194974516,
  38900785535282102, 36901260592798081, 41464808951832735, 37056514226788671,
  55698205639378944, 36152432673274044, 36044451163947318, 40479680269162515,
  36119302764382477, 39195407723051446, 49810455514128564, 70849688920690688,
  45336465773529608, 43401479557528520, 41450824920803510, 43523154849421737,
  37569875392393219, 36194107748344104, 43548728597938959, 52869032760597425
]

private def proofChunk7 : List ℕ := [
  39199112131658257, 57211056761653412, 37833646230847698, 42611514796625101,
  38565688646637710, 38018193293609383, 40540008444948490, 51934765481841532,
  47237306701883707, 49803559408663393, 45167304211694403, 48171961994465443,
  47088768720795896, 57104718732281244, 38035689365164353, 38020614534994085,
  42000167526570468, 42610413937903725, 42628410369104501, 69933509373059184,
  47134854945700358, 47168630572696181, 47061726454340217, 69933509371986294,
  47185483231123749, 42560962788841839, 47132172306066045, 46130399558301750,
  52886629558948423, 45235439601990164, 42628409881146293, 36999607510851833,
  41746278463342022, 39964019888609285, 51792067294457235, 43623639343722688,
  41609699774390640, 38265745650096615, 41552781340901697, 36986095011596718,
  55592982937719358, 36152432442599757, 59869897819814258, 52552347721697280,
  45290449514338823, 52974603056733118, 40658798764200466, 46320982461461708,
  37617067667617881, 46267563403041345, 44123530475403322, 36172200667178032,
  42039630947248134, 37066786809839671, 38782680181145654, 37014019823846494,
  39079495350227286, 57104720485895002, 40718815744868384, 38808388859144829,
  44028345640153170, 62119509733105777, 43812325800284207, 51809221402509689,
  39444835674650707, 42558685360671089, 38195831423408257, 59869897819806080,
  38900785581426688, 45290449515940267, 52728278155297726, 41189236809787917,
  38932389040765307, 37423519303354456, 46250641215115843, 36044456714186765,
  49786681276915983, 42017123916071222, 69015245595258217, 41896444348717061,
  51020512755544125, 36426201887260679, 50806975529399488, 36091915959339042,
  57315769184301214, 36762772803809362, 61872646506034636, 36704970987153538,
  51967458780740430, 36507026303254554, 42524938850108289, 41239272511236362,
  56313043248204151, 37069889200220241, 51248796931225973, 53062577188133293,
  45248504844343818, 48171962095139766, 37833749539051813, 46145070952530085
]

private def proofChunk8 : List ℕ := [
  37634642719938639, 68099852835252805, 37656488474867712, 50331295846871822,
  38281070712146260, 55698836949053267, 42045805711976939, 57104720535579458,
  36082956714258512, 38020618947496094, 43811810497681582, 47237308273039737,
  38266158826895656, 37930893562380657, 38202695257661455, 59869897819810178,
  38900785581426688, 43548728599912976, 48171960736166833, 37833749540235789,
  46145070952530085, 37634642719938639, 68099852835252805, 37656488474867712,
  50331295846871822, 38281070712146260, 55381052318822227, 43110485626884497,
  50703618172532797, 37021228574851158, 47237309501850798, 37507897869273125,
  61699954460996808, 36790682591807558, 51633402621281116, 40421106592245780,
  60888517035266156, 43130535456358477, 47204065889172085, 42065177160695871,
  61083541409065227, 41771615792939019, 50105841990337573, 36427611683293314,
  59868984086096725, 46145070952529920, 37634642719938639, 68099852835252805,
  38280666853961820, 40658943814799187, 51728793824112749, 42083765832385398,
  56524394381552763, 41714226313791573, 42664849473395057, 42609202782818319,
  50884302427921297, 56386684770041856, 43920043821715465, 47220641300261236,
  51799164821707665, 41183311247958860, 37948606007449979, 41826652321448202,
  42524369700441237, 36295833192999224, 51992635943149908, 51623139617801096,
  39057866975346697, 37896791286956145, 37983659976448886, 37423519303354456,
  46250641215115843, 37662937830273037, 38018191544922894, 42081436771274981,
  36040438180346197, 43548728598272519, 52869032760597425, 45290604155771407,
  52992203836908478, 37580166206427666, 46215353755421257, 36262486572402778,
  49786684426015302, 38282924704940342, 55293074208730963, 41914070674336382,
  55806507631305819, 38252844306000360, 38826702163989709, 38815588621070343,
  57230863628624727, 36082991535364113, 61801639161438368, 37712673502513186,
  62208405934728645, 36388260178440237, 51809223373292413, 36950969784485936
]

private def proofChunk9 : List ℕ := [
  60043260051096468, 40134588741916904, 54785559268872999, 43191129508169962,
  54576451193690375, 40099423679766871, 60324273105716009, 36704696414140651,
  61890303484845243, 36493907817554029, 47220349477821328, 41610907212376223,
  37912108474167925, 40709255913519419, 42487951602657392, 40025428438255807,
  41590678022551929, 38900781523032493, 45237629601274378, 53062581200382901,
  45325633888055822, 42698755275789252, 37579684368218453, 46215353755421257,
  36262486572402778, 40796287083336262, 41489092409655756, 36117603172757512,
  36132864613431308, 41552779160635451, 37234515049068920, 55645128484451408,
  42784721845035483, 37033979140109153, 39934726206978135, 50719890860208975,
  37200352501946406, 38843573247986863, 36619690154235940, 61872118526186937,
  36833228403648607, 51633407213673926, 36599417869584408, 51950141468367693,
  36863412312776756, 60043261960053634, 38357744025835891, 54538753251781401,
  40147681939053185, 54819657995016457, 37676733345384679, 62136542549859165,
  38831419226357786, 47097007680644509, 41571255208626494, 38001407236258167,
  39392058437521493, 42663002637894001, 59869895538141199, 52552344345262080,
  45272848735766955, 53062581225552829, 45325702615904780, 42698755275789252,
  37423519303354456, 46250641215115843, 37662937830273037, 40796279471190798,
  37207980314892416, 55470203031487559, 40084552254921114, 37106142740933726,
  41000351043357057, 36978835861977145, 39343404602771950, 57230863671200579,
  36082991535347750, 61801639161438368, 37710508764031022, 62208405934728645,
  36388260178423923, 51035124455758717, 36950969784485936, 60185320355888020,
  40134658086344936, 54785559302503207, 43191111837567302, 54715848660637959,
  40099491803652589, 60324273138895657, 36335260507224239, 62030439677779139,
  36493976407007341, 47220349477821328, 41610907212376223, 37912108474167925,
  40709255913519419, 42487951602657392, 40025428438255807, 42609246377900409
]

private def proofChunk10 : List ℕ := [
  36035964742445969, 44324794019862821, 42486929400442009, 47361371574868441,
  41588058239736177, 36032011232314491, 42453098690238757, 41306583246532979,
  42609238216515954, 51236060186559381, 42698752384471357, 40658782208096504,
  37893647584229485, 38838290208776603, 52091427576584509, 50321040120480661,
  37983668057186304, 37720887139760646, 47098573325872260, 36188063207242228,
  61292127077875818, 44847954201397687, 43579058801474171, 45237629599352139,
  52552347675552693, 45325788526221831, 37983662868829124, 41892486116555284,
  55750661103071553, 37577435064174682, 37066786809840201, 40997225398215049,
  51177361646827577, 37569874765432875, 46215353755420831, 43229000508778587,
  41643634889797957, 37197054684051832, 38843573247986863, 41015219801972845,
  62013275692443088, 36516404850870320, 51738797100043137, 37056763248089124,
  54891572965148447, 36134420156543068, 42524935528665901, 40658730145257778,
  37893647609978989, 44883087507827190, 61292127077876345, 37142561450879020,
  45159147260176650, 53062581124878499, 37579684368978450, 46215353755421257,
  36262486572402778, 40796287083336262, 41489092409655756, 69015248773853192,
  42030525904443397, 55295471900059967, 43110512544309590, 57650679628173373,
  36153308485896474, 57122398524530742, 36663490119018521, 51633407289515443,
  38846760757272628, 37824583420206233, 52886629557885037, 45220080771801616,
  52657082550207403, 37423519303354456, 46250641215115843, 37662937830273037,
  43578129788809998, 36143560475047936, 42611513693152045, 36478944568117420,
  43471530432367790, 38583263774464361, 51723227797410217, 43689121367316594,
  45337602274306311, 40560512270363061, 51986735940672401, 39786009946519865,
  54714158713463587, 37280137126961565, 36040436917229833, 45237629601274378,
  37983661790872501, 37423536487397465, 46320984206268995, 37662937830273037,
  36172198523699982, 37759814895501772, 38915463518375941, 39733498988556313
]

private def proofChunk11 : List ℕ := [
  42611514796625080, 38565688646637710, 38018193293609383, 41222185618231525,
  51794096696066577, 41272179031238758, 49964398768901252, 41434110091632891,
  62141446022834255, 52728277006061568, 42145906896505352, 47976892095718061,
  38548149042004178, 43507324698388899, 36208422459091148, 50877755978027436,
  36194910294163960, 36032018694532556, 45165070855840272, 62047781636829347,
  44123530475403282, 56736177792758832, 42198852767099041, 49788970313388713,
  41843255889164329, 50140190274704423, 41281285219690797, 51074459990029185,
  36085250824415311, 37594893236865184, 47247767031795975, 52992199852013675,
  45283689215922706, 68099513000166334, 36143560475047936, 52162219538187053,
  37758682467829812, 38826310068025349, 42406301591986311, 56385545207083801,
  43319668464971989, 51074454696131987, 36329238584713396, 40762504145628355,
  36044448544155078, 45213320473106560, 52886633536576427, 37762041591134208,
  46287089167972357, 36069006565349377, 38843574351405381, 36830830766946341,
  50894472606762178, 44053610679152657, 41646254795192635, 38096489046212612,
  46215843390620223, 39517032072472597, 62135679527440474, 45317472823499389,
  52869031674287044, 36044456546109960, 50331300309917967, 36951468340988064,
  38826309644383697, 42174338334812507, 40726672810476199, 41396715911657561,
  50122751596575780, 41298869187606957, 38914600331395977, 38548149042020560,
  43507324698388899, 41697157460076748, 37424166748834480, 62141446070384805,
  43650684361404416, 42174338334812507, 43543766539606695, 39814751421536399,
  43612852036460969, 41676644696287883, 36029298733335375, 36407743705397315,
  37594561937600573, 37056491701780799, 55646958089603072, 36152415430502421,
  51178435397681243, 36116765811063618, 41746276001433659, 36152466397608312,
  55733742278602806, 36101889272174713, 62142578989750364, 38280604474890877,
  52552344345263435, 45272848735766955, 40796283481392061, 42344435171819980
]

private def proofChunk12 : List ℕ := [
  38826309233111822, 37124537728014337, 38932189903267218, 36681082305601716,
  57298047058635951, 37024473977063452, 50894472631862083, 45571149380888598,
  41659078476955971, 42226186211964995, 37102103185080897, 43576524268511245,
  45317477477761884, 52657081417743300, 37956868148361257, 57211052424698017,
  47506119565082946, 37916636539275366, 43546589737779575, 62153418450420657,
  42174338334812507, 40796287083254439, 38850530430255564, 52162214622336153,
  42198852766822759, 40673911033225897, 41210082656043258, 56314746991602453,
  47524166565667228, 51181301756360089, 38616257872619599, 43401153123929268,
  39621254596868301, 37612181470577061, 36031117425919015, 36224605962648058,
  37923908423082076, 45176143963226487, 52657082550206627, 45325694021773835,
  48171962074166212, 44105922170648594, 40796280103979820, 36434835908081676,
  43436672469543343, 36085225592011004, 57227632097382560, 37956799368120354,
  49979661559616712, 43969813988050979, 54818119306199045, 38676756404127815,
  57474235047926563, 36322968109602867, 47238705288212623, 45360818258182251,
  60993823492354738, 36863352809320563, 50877084420716691, 68085445763404637,
  41715736720181248, 37916636539641947, 45167424487555447, 52657084672528547,
  45290509649685003, 68099509691913150, 36069006565349377, 62153416880695621,
  44103688150906921, 43559048725977900, 36681082305063456, 61801638096071855,
  37024413507766306, 51158759149454147, 41665623861389344, 41676648202139705,
  36340122439563411, 62030438344029379, 43577257163415568, 48171958055164541,
  37796246987282951, 51985447450086803, 36094278157793341, 38915298937628832,
  68082681788426669, 52657084672528384, 37655500906408459, 37066786809580374,
  36637282339747877, 50913019877713081, 36598971209750584, 41715732433646413,
  37579658551740736, 36173223087966412, 45282288451410557, 52745875571620798,
  45360929941875213, 36152053046743730, 36291193756227603, 60381015885896265
]

private def proofChunk13 : List ℕ := [
  45601737964378117, 61221154857541797, 36082956986146860, 51826989979570334,
  39290173328207946, 40763271707772052, 36322968150759881, 50139066557111178,
  36890848528439737, 40796282985460922, 37586513904713832, 51124382277546040,
  37448404546486294, 62013578496269510, 37496722555820206, 56630136526934927,
  42615208419068191, 59376107342232613, 38458778858903792, 40727424732561937,
  38687484901613599, 43577215544907981, 52974599075486333, 39047558069588498,
  52038577303156118, 56636411121926227, 36032018694531501, 45167304213656078,
  53062581229748387, 36351385647548843, 54891572965148447, 36815154160894140,
  38933084809190236, 38211585311049830, 56718594628756944, 39617680308265120,
  50213737571182913, 37475917609580556, 56401187880140222, 39557302408761697,
  51967461213453096, 40486509868249139, 36085363932809485, 36291193755148296,
  55295282937598537, 36410079161022637, 41716718036639805, 40132767963552136,
  46162010262528583, 41942495250776341, 57209996491891528, 37262544920649850,
  51738795351860665, 37903474340962368, 69003987370252493, 46145912765968384,
  40941991664683234, 46267565680904773, 50702527825570189, 42626788581272723,
  38900784415412224, 36353773645210128, 52074493463498527, 44955422874714152,
  38862015837879496, 38255961265467395, 52143692353626976, 39642170858455201,
  54891572965146947, 39624939162060806, 39688753639752001, 68085445745573949,
  52745875571619840, 36054706482455056, 38934764664657747, 37516934673395715,
  50912117980839112, 43372160833216555, 55823421225170003, 42276764923849105,
  50333521956315451, 41660445962029452, 45211925777050435, 57104722620056491,
  36046862394132517, 41746277116966739, 36152467179821061, 41573149120450616,
  36101906359773448, 46181432103917890, 39429080848931094, 43583018492783175,
  38288664970659614, 52886630239845707, 39143120779778049, 38861461824585783,
  41861216859717882, 37084388550562906, 36088919103973755, 40427372628969630
]

private def proofChunk14 : List ℕ := [
  36032020044449848, 45213320473106560, 52728278075399083, 40399821795617293,
  68099509691912303, 42226271680894977, 46145311445631553, 36407639187003646,
  46267563403259965, 37868237892385006, 38931727493764184, 44123530471790597,
  50930134542214192, 36901216705425415, 61696106366507167, 36533997038061601,
  51633407213673665, 36423530398345236, 38017447953005397, 40977665740171549,
  37912395238488865, 36918310738288649, 49909947198936197, 43969694815275250,
  36187181639481349, 38632457767512317, 45336502376885538, 36224606830868694,
  50261747596146952, 37676733346130120, 61238783802243933, 41678088976498714,
  52552343661296045, 45273011968088583, 37983662868829117, 37197054962366482,
  40796280129113263, 40436395975737804, 57421087801323576, 38211585311049756,
  62013572972950992, 36878686390886452, 37948034897955721, 39627705410605065,
  39617657917734920, 43577213303614293, 48171962069968896, 38328013848707094,
  40427259638982085, 46237265584329548, 68999302697044542, 41746277116964864,
  38712301417310277, 46162009187791427, 50896471268646916, 36032482769102957,
  36597676252178955, 61872651970596024, 37948630335488078, 68085446416333437,
  52886633494630400, 45360774903636496, 51158451518350002, 40504548152184893,
  38931727493763907, 40698054394419201, 50808982310525773, 37272379543887896,
  40690901861213625, 38831426839513929, 45360774901662125, 60870016735691442,
  36388304369600582, 36032020044118298, 45325702615904780, 37983664034843588,
  40538325926128139, 50720461855691073, 36031588759934977, 45370415514542351,
  37114547915470860, 57562360491130050, 38220776896094249, 51826984288662992,
  36793043568472081, 51229531918357340, 40713782948569140, 56401184558172269,
  38871207153791027, 50000029897112728, 38850488293724315, 36187181618625324,
  37631997703231693, 36085363932809272, 40262321720795144, 45337359160247339,
  43844228878981296, 49891990489578520, 38413638184742923, 56367446172750876
]

private def proofChunk15 : List ℕ := [
  37920618806135049, 41623147870624059, 36598997118517302, 61872651970596024,
  37912535430332555, 45159143149759101, 68099510736277667, 36478901280184574,
  38843573223346341, 36739880824111292, 55387546737272216, 68085446417735736,
  41606374338088960, 37197054959278187, 69014155134291119, 45564268682815490,
  39811152716417347, 38866611220018006, 45360886986047917, 61133710610696882,
  36318063874682925, 43581320227678473, 45237733089608055, 52552344345263029,
  36351385647548843, 57122398524667679, 36082940559829017, 62136285858433184,
  36058698767695898, 50824036694945619, 36528636859631650, 37034303980352705,
  36845811672164447, 51738794717666749, 40540016084883492, 37066780308410689,
  36372258893625344, 56649321583501843, 36918310740416856, 50245006216301701,
  40292883946305765, 36120635369913113, 40479697424441703, 45233435928707341,
  37289250812682341, 54730066080864521, 39821142123944086, 41641470227182422,
  36152466397608312, 60201968555323446, 36104174639372409, 40638045372174652,
  41139637315494023, 45301138736227617, 38019145124579466, 47604457010881924,
  49893598355690624, 37021356701244051, 55294508480451394, 39494981746100343,
  50246024765126711, 69003721270477661, 37066781398953984, 41738269500782689,
  37102103177271871, 37669844744777735, 46285708692243812, 41696015011686601,
  51177948925518142, 36044451378496332, 36119549690157057, 41552782390181947,
  44038181900904469, 60324267598639686, 42629554539939933, 52974601970421760,
  45167295619525133, 52657084672528547, 36062048731494648, 57122398524667731,
  36082940559829017, 50824036694943904, 36528636859631650, 37034303980352705,
  37707433785047308, 61872117251147205, 36393225134278683, 51633407167374205,
  36121783120300288, 54891572965146683, 38855687131904012, 37928830895708267,
  36918310740416856, 51160358236359813, 40292883946305765, 51071382167550745,
  42354408574429635, 36187181597121324, 38667642139601149, 54835454893282342
]

private def proofChunk16 : List ℕ := [
  41203623779715173, 46145911663442239, 40941991664683234, 46267565559417413,
  43577220031178773, 45213320470331767, 68099509691913131, 36478901280184574,
  38843573223346341, 41261295712704548, 56190172840673917, 41489092889823404,
  38843548359166159, 38829862076584365, 44105021096216748, 42627284846869292,
  52886633494630400, 40395380782670352, 47219970438232175, 36044456546101408,
  57475489308133647, 41362898809145527, 43436079763977005, 44107261744593040,
  51986732630953992, 39340673871939841, 37928831550335083, 39786009946519865,
  54714158713463587, 37280110350524829, 39054654593130609, 68099508596441253,
  37762041591134208, 38529974508298245, 36032018258634032, 44123530475403282,
  36187181638978608, 41486869145872637, 45305559238351631, 45480302181649046,
  54469227411374347, 37021304083481084, 36044897947095901, 36152449149585422,
  60306817322199094, 40324067100389551, 46147914212469313, 36260244599478496,
  41632518768046660, 36044456545223031, 50314627246874895, 36053116424046598,
  41676465627993939, 50244856715022712, 48220183520614509, 38900783337457595,
  45237629601274378, 52974603090291637, 36351385647587856, 54891572965148447,
  40479697424441457, 43436671404171533, 36437103051880700, 43508123545479599,
  41237055619813386, 46320353978354300, 39551795562928133, 38826681292747925,
  36551503280144387, 61872119599926453, 37959085100771423, 49909396305690060,
  36880927235500052, 52073097850952585, 37413126067190099, 61206287832458633,
  38182217732374817, 51036112080390985, 41665684083234987, 41643231138011193,
  40963794535022734, 40673229744552199, 36152466397608081, 60306817322199094,
  37388352760715773, 46148943901964871, 36262487021197448, 46131679232395406,
  46320346117869628, 36262487021193568, 36032018257242323, 45162863202785973,
  52657084672528547, 45290509649685003, 68099509691913150, 38025924381800448,
  40763268356125484, 39231992940747209, 43577220996260261, 41450790263289879
]

private def proofChunk17 : List ℕ := [
  38018493945237929, 36080087523909928, 45370411264780613, 40858230470557879,
  45267058035932464, 38762484204648538, 38826483699027087, 36621872024322051,
  61872118526186937, 36833133125306396, 51738794675748294, 36652228816717854,
  51967458810102561, 37413126067190099, 61116909563028873, 38727626132166994,
  51053386472377165, 38582404557949248, 36978835450801223, 38169254836752542,
  46147913122591035, 38531896314042592, 40727647185019201, 40277551033626635,
  59271138308068388, 36578699441633426, 48220183520614583, 37983661790873531,
  45283689215922706, 40796287083254718, 36141325638271436, 38932986313828361,
  38847181386229942, 43401479557527981, 39674038885108020, 37948160442187889,
  39291186246275081, 54818122687202452, 38676756404127815, 57474235047926563,
  36311638052984883, 38755973074001351, 70849686026303649, 43544382084059666,
  52869032760597425, 36028857202571282, 50314627246874895, 36169561044699142,
  43436671404171268, 36437103051880700, 43508123545479599, 36637282338164746,
  49909397689787577, 43969753611028510, 50879371498094777, 68084056832273239,
  41746282527590400, 37252149972942939, 41641169544947029, 39585133037238404,
  50883922016997564, 40732726123985751, 36132864080742174, 55592202596108347,
  41677478372163672, 38280597077648195, 55292816494267723, 38984774548883693,
  41658821378062397, 36031583770796354, 40841093924946088, 41644038583687485,
  36032019364747268, 45250824133008053, 52992203870466998, 45237827595999751,
  52869032819325877, 38281551356989970, 38862471104390475, 36956373036363779,
  52073100254202772, 37479138825482295, 68099510563339710, 44123530471684108,
  36187181638978608, 41482409086032055, 43472458145444623, 39216685052160160,
  43523155956441507, 36051853645154511, 37066780308412243, 45484958535442638,
  50210163877335568, 36566493582409866, 57527106108456120, 39102456459231471,
  57421200779443659, 38323606985115675, 51950138163303877, 38943808670617609
]

private def proofChunk18 : List ℕ := [
  61292127052756362, 38891023789475979, 50913499416716689, 38727823855890532,
  51036112139148109, 39149778743466189, 37103639701342263, 38580145061755189,
  41667703140045895, 45193736149270903, 37983663938165169, 45360972898310663,
  69014162088432306, 41237055620604017, 38862471104389756, 36956373036363779,
  40796279466386324, 39248244401865164, 40763268335157251, 37163701040077011,
  43436675543814932, 36437103051880700, 43508123545479599, 37270592500355082,
  37946804309894585, 38838290207690761, 41746276018449248, 41659887268788321,
  52992199852014403, 45193736151233038, 37983663938165169, 45360972898310663,
  36997893353374386, 38032820177270802, 47219970438232876, 36082957207021740,
  52143692353626270, 44123530471684108, 36083145572889648, 39743060027908104,
  49891993774317835, 40465645030342762, 43611228572287399, 36208370894313653,
  61801955919483306, 36188063220361236, 51229817584185450, 36322968150350029,
  51053388875559818, 36740318593179689, 41746278270461336, 38747400256477189,
  55646403992500281, 42276747468802238, 39336163693830459, 70849686026304323,
  38284318456779282, 47219970438233419, 40465645028321452, 43611228572287399,
  36208370894313653, 36152053046743466, 38025924381800448, 36083145572889388,
  39743060027908104, 49891993774317835, 36053613854599617, 36997887917305683,
  44763927557046457, 37105313631229005, 36032019591186439, 43544382086699701,
  38900781986333617, 39342057275109900, 47219970438232899, 36082957207021740,
  51826989979570334, 36028857202571282, 50314627246874895, 36169561044699142,
  40727724297807876, 37900337878712764, 43472458145444992, 39216685052160160,
  43523155956441507, 36393225290096682, 37893646506371965, 43934956475142309,
  69014157969839493, 38096489045678085, 37014717780476479, 38538579747661845,
  42632679493427782, 53062581204578304, 43544382086699701, 38900781986333617,
  45360809666028048, 47219970438232754, 39070759153891346, 38808388859386021
]

private def proofChunk19 : List ℕ := [
  36247737383936041, 54891572965146631, 39248244401332337, 40763268335157251,
  37163701040077011, 43436675543814932, 36437103051880700, 43508123545479599,
  37270592500355082, 37946804309894585, 36815154159243273, 62207038507574108,
  38838290209349684, 62030521794194272, 37800265132036112, 37014742468250454,
  38187183177869314, 41571259364062025, 36981506681989219, 60940650257960016,
  38484487648321778, 39776170736313216, 45193736149270903, 52886630239844785,
  43548977737376272, 52869029245207473, 36255562779169298, 45370412153962503,
  36073191734155265, 43577221675249989, 39060117458749647, 43401479557527717,
  41450824920803510, 50314624536433065, 44070737794844678, 36099234495576587,
  36997724473985179, 62207041229376966, 36951424824528912, 54469223044782996,
  36777564883689536, 61801956796927156, 36968853776517242, 61221151476566125,
  36815188815286334, 51229815143080796, 39290524821756109, 55293486513183041,
  36407690807380304, 46181870191179837, 37773129716742380, 46216417829200189,
  38239606106365965, 49981227591289684, 38415022487038138, 40673230834667783,
  38461054309656727, 56508570241826088, 38323547187576867, 43542026335126981,
  45290449514005272, 53062581229749182, 45308101835721131, 42698755275789251,
  37084388899141845, 54891572965148447, 37112314395138067, 62135958430196930,
  40410223913361495, 50138291902849132, 40892074498277470, 36187179815129900,
  43791445517691133, 54554966668361731, 39655047065831845, 40673230834667787,
  37159207276954044, 57210152008350484, 37271641417924746, 50210576227859897,
  37376248667432980, 42524939890306246, 38961839508170882, 52055995265941871,
  37076795352442961, 36943721098652021, 60964625056536688, 42627696907763712,
  37331529357289550, 42591967166880902, 41735387219186112, 41607789059651584,
  41960121366607969, 48137684677304643, 45387845941760428, 47095495876921223,
  42596070199116170, 38019832662903415, 41735541876196441, 41570921076600832
]

private def proofChunk20 : List ℕ := [
  36101942334319014, 45254951093633146, 60960593221261834, 52869032743622656,
  40397588437772811, 42627698031929455, 37408692818012206, 51950143901202541,
  43812214149072929, 42489725356886393, 38888670296246810, 42591190775956621,
  37107332500676623, 41183313476313516, 47165683150530939, 40817042111309965,
  42665124326891893, 50719517970242001, 38861166932419473, 45264700639449515,
  48171962036411325, 40403299058145802, 57122147276951663, 36847444001585336,
  37947019075050941, 36668996403464220, 36997887917305267, 38743914920634424,
  47218372487690297, 47739679605940402, 38017781841216593, 36744725629456393,
  51158458552307096, 38026344157856225, 50244245890847040, 36040972279044620,
  45325625293937167, 52657084748032964, 40399727296322055, 42698756366295151,
  45158104426068181, 48171962074165887, 36062048907442316, 38934610045835091,
  36681082305050642, 55293154555184303, 36778019826202624, 50120443792778005,
  42353602148182467, 36064050148291372, 37686956960278781, 52073100254342345,
  36275611699386513, 61872119261223497, 39917606766643227, 61801636863057355,
  43474853052540948, 47095495876919931, 36192513866582458, 42524936594569322,
  36744725631080500, 61907311270321560, 36303074113591392, 56612714583400820,
  37852079977642141, 45336500623244695, 38446177160190123, 45282556773491541,
  37179187750590684, 51967461213433027, 38569408035852350, 55715942886006840,
  39644756253010045, 41677865762480451, 36101872412711352, 45254043685773628,
  45264700637233579, 38900785484749757, 45360938535967242, 36153146485418674,
  44123530475403324, 38826109911649328, 39276058738229251, 49909397639457551,
  43969753611896860, 36187181639481349, 36174028960459005, 51633407167373314,
  37687866171234305, 52073100254342345, 39389867101788305, 42646178197842289,
  49965477384128739, 43548883229345161, 52552344345263025, 36044456721397900,
  38934613179916559, 36681082305050642, 57227633595106479, 36654977599973418
]

private def proofChunk21 : List ℕ := [
  50316735895444257, 44070737794844678, 45370411025711627, 42513967840543164,
  54818122687042061, 38405992744503367, 59129832822770716, 38461046203697508,
  49965476779981329, 45213320470332809, 52869032743623595, 36044456721397900,
  38934613179916559, 36681082305050642, 57438733007383727, 36651301166676152,
  50316735895444257, 38016731255425030, 45322088516780298, 51620937526905151,
  39392126672306804, 42664019491989873, 49963217790951740, 45193736149271945,
  52657084672528817, 40399881929337355, 69933512052977775, 45285508997962021,
  36153147807273918, 40465645031716924, 43541710239742375, 36208370894313653,
  69014157944943020, 38514733184440743, 57227636430152309, 36848422953535521,
  51633406152336829, 36599417869584408, 51035124455758669, 41659233184508082,
  42664848382986297, 37138015311862066, 61134766912854646, 37351415677164020,
  42502854136689007, 38270849516451856, 62153421741975873, 38622236044341265,
  47224677919432849, 38900781523159832, 45290449514891784, 48171966356892606,
  38297151869286918, 43541710005251403, 36062048907442316, 37066780308412243,
  38514733184440743, 43401479557528181, 41450824920803510, 43558339208026537,
  37006830050070577, 48119010173007302, 36338249976387838, 42664851708871510,
  45564690613639474, 46271841395931459, 40218942004566239, 55293156161618703,
  39442205186425263, 41609696049887551, 38932839173577162, 39784086687974220,
  43561496118464887, 49967275104860294, 38211646077797769, 38844956143814817,
  48220187891946317, 43650681026920379, 45237793233678860, 43611229667759029,
  40465645028841653, 38808389966995879, 36762704195444746, 57280433113413068,
  37936587242999855, 38843782472508861, 52552343664259237, 42671342004975829,
  39056838360175020, 36153144915020568, 38847215203579964, 50895440442548389,
  42521362309572786, 47218806800346910, 45325633886094156, 52886630239845316,
  38763705136419346, 57456604269779109, 40499989098180625, 51158451518350147
]

private def proofChunk22 : List ℕ := [
  36753316906240454, 57315766864762316, 36080087820523631, 41642374556864837,
  39700547464988799, 57227982733088829, 36106389999442378, 38211083110101308,
  38853925230145856, 45247105834050172, 38900785564648374, 45308101835747854,
  42698755275789251, 38758756054186197, 57456604269779109, 40499989098180625,
  51158451518350147, 43805472008145350, 37067694553532793, 39690763457173576,
  41574270048180285, 36990500617750585, 46286177766451519, 43264168694505476,
  60272561719822703, 36423195990597757, 62013577623667904, 37496722555820206,
  56630359865068431, 36295867233970235, 38853925230145695, 45159144903828092,
  38932843141816483, 36707694115352579, 69014764575226702, 37210222784813310,
  46215843381750855, 37243181930233944, 38211364401214805, 45159147521073312,
  52886633540772003, 45149703433495056, 42627704525202047, 37989648950465042,
  41746282527735867, 39060125553862811, 47095495876920088, 37481750301306883,
  57562360491130302, 36856602332913705, 52073097829843842, 40414638517242298,
  61854361818603628, 37969858098743404, 68083129398679980, 37142560099670128,
  42592037018991222, 45496556016922816, 41676980999295868, 37260774869942292,
  50824032962892981, 38131716502183940, 36998059707774049, 60964182195019783,
  70849690040559616, 40399778438023688, 52728278050426991, 41199862566615558,
  52886631128410491, 36839412488049170, 47095496984026557, 36727425141565618,
  37947015786892151, 37727586016776201, 37067691017787763, 38765936852506696,
  43472458145444005, 39216634707933207, 57298045326680483, 36454686018852894,
  51035125797937993, 37024258924333376, 42664850539254595, 38147530242770977,
  47201374110450297, 38803029001220159, 42502854136689013, 38270849516451856,
  62153421741975873, 37637073625853969, 37016709567842414, 61784721261728596,
  45352658950316668, 51738792537477810, 36291194053056623, 52095085625479753,
  42656215134238914, 37102104363564103, 36099629649619195, 55451160315881786
]

private def proofChunk23 : List ℕ := [
  40326230647685315, 60185322314799681, 37880985040328856, 57340331020020293,
  57287322001604930, 70849686027160396, 38759307479978514, 43472458145444005,
  39216634707933207, 43558340336349603, 37295941687603238, 41746277116966739,
  36152467146795259, 60306813946318902, 40324022032576747, 46251972647273025,
  38338347816615990, 39284487749659989, 37084803036750143, 37067689479949132,
  36983800239659080, 46216418916375632, 38355964976081027, 50214867847626940,
  36242231123773214, 36099235611404295, 43848894091675712, 49792862334058762,
  42344435169625137, 50219847116798050, 59867308622401310, 40224947637352448,
  50000500741333775, 40479697424441535, 54540183382909197, 40154423475372512,
  40657382414186761, 36083351740242457, 36035609970107171, 40154491695194625,
  36064050991517961, 68088635320717580, 40796281664215040, 36174028959922188,
  59270132228927492, 38458778859436320, 40673230835221009, 37086141292240927,
  41698938890826939, 50877985472442688, 45220140903564057, 70849690007002027,
  45290406158371336, 61801635937031102, 40465645028321435, 43508123595487655,
  36566947974682805, 57122147708981675, 37295941687580728, 50824036694945619,
  41665623862151196, 62136283325380665, 40386367927910426, 40796282985460520,
  36154734059603982, 60061743112409142, 39288343222155688, 55381053396754751,
  37764523344660649, 40727648283945543, 39119241676876127, 62030439652559703,
  39365969689989136, 36171338406591266, 47771968721730034, 37752926844272905,
  36040972496929090, 48228404719131151, 52657082550208443, 45237578458429688,
  42627698031930293, 45358146767305236, 68099802840195762, 36516404849344636,
  47236551176121217, 38024333480532004, 37893646506422385, 37351398243051659,
  69014764575226223, 39231992870840349, 43611228547309989, 39058252961237300,
  43540923228951320, 36528602464739338, 37034303980352705, 41419178781276197,
  62119908880536179, 36885909682813011, 41746280807992201, 36295849958164600
]

private def proofChunk24 : List ℕ := [
  56506613242308980, 37336039695880315, 61204105989002115, 41160759150104639,
  57316333360587553, 37744636541919443, 42540680623145279, 36034268078260590,
  44599413742229797, 39740878689198449, 70849686028438348, 45360809665976842,
  37983661790872242, 45391062114228517, 49963288516114311, 37986933331445880,
  38932841828290619, 39216685055121480, 43472458145444259, 36681082813106484,
  57298048124003503, 36564182038865966, 38017688466938283, 43805479881498634,
  50718756032844153, 37358150109843465, 41711521344192879, 38096489046212706,
  42521407019827775, 38530082955978773, 47205584470338118, 42648913831903295,
  39775933992907388, 55592202843793783, 43081780379134622, 42521406131173747,
  38092056929476623, 46268669315000895, 38861760266092551, 45237629599352201,
  52552347675552693, 45193736150684178, 49963289375316401, 36637282339747877,
  38931727569183929, 40606382840158466, 43576121500955047, 36208421238556933,
  36040969426378789, 45232732439386631, 38861760342561717, 36088377528443091,
  37930893792544926, 37936450022785054, 36030214685384125, 39784095284025866,
  57333918596122999, 41691540272013689, 50701254980160335, 45078165332176956,
  38932177732073497, 36439346579888821, 38932177732048919, 37400989296431285,
  36032431027237029, 43506447807752270, 38036952620101632, 37402389866612105,
  38808388859216037, 47059417400836133, 37301221383704576, 44573179665973879,
  38932177731422328, 45237578458536455, 42627699336844213, 36082941283813490,
  61872119574765728, 37531838119131175, 42523445255541882, 43950745385156924,
  36032035781135180, 37894635745675384, 38140813867221100, 38844904033503345,
  38932178415925248, 42505901319395331, 37527354951598446, 36292810248890745,
  43400120540942764, 37985232037431409, 43650682108187047, 47082155712466954,
  37300820458340984, 36433961145086583, 59867308622379591, 36034254953588974,
  50894738226432114, 38732573899227773, 45352661739616328, 61791428363238066
]

private def proofChunk25 : List ℕ := [
  36380815433699328, 48171958057952129, 36036516950104091, 51950129314632210,
  36879151226947012, 45352659425572912, 62108242234344114, 37489664320376832,
  48171958056814029, 36041548311351322, 36997211901760018, 39154253847069507,
  36035974203033711, 61696767769073792, 36670183854571681, 36039148560042020,
  57227982793443755, 36547089693409441, 43540661138212893, 38838573352422321,
  37936907153310905, 45229510997952620, 38873757728707509, 36838436695463936,
  52745874889363615, 36041424889808945, 61890015224771084, 52745874887216314,
  38836414745645171, 38053019120592896, 52869028779461825, 36030186193477660,
  38826771044231693, 37110151731217602, 45282293077833789, 57468775775189950,
  36828676754505889, 36030167951235117, 57545140794694159, 40751777196277921,
  45299879742691458, 57562999120391107, 37507266245591040, 52992199854284959,
  38871659276486697, 37947285645066240, 53062577187872927, 36034201635698775,
  47939678140906004, 45387842633570445, 47097486695702407, 38724721714438144,
  69933509373053301, 43577169791912056, 45017814288827055, 43525841876037787,
  42627696442987182, 69002465336683007, 42963357082321532, 47233526210984096,
  39058185063147520, 36034268078143855, 42521810373953621, 37524135504154943,
  47220580591997305, 42661781302808402, 69002018412663183, 38266243408462145,
  68999313703540863, 39216420248266752, 36034268078152047, 42557064254048341,
  37524140694167875, 51992632927533433, 38139864198939468, 39744477879249009,
  36468602346234639, 52093633453480367, 45494364276786044, 36030183502317783,
  47164867803445273, 38932177733589099, 56560778350413909, 42661781302911344,
  37930670475688149, 39776903812350111, 49921170338204023, 43928659718832555,
  36038813551341797, 43999028463778005, 38815347826718958, 42627696915890176,
  50338581617021390, 38143081463153806, 57336087865667697, 38139862755137697,
  51072891681173617, 37400995174179245, 49810454776705189, 39196808173322668
]

private def proofChunk26 : List ℕ := [
  51618652589121716, 40658764067505032, 68089013509732565, 36029279856365888,
  37912424263002190, 37400990203079510, 51176588712272037, 36044450551892397,
  42520984112408654, 50708000147116088, 49986653127557549, 37824145362501632,
  47233526416511299, 36944038951299072, 41676352848650875, 37014442055215104,
  46131681459558561, 55381120791702086, 36121783123482697, 57298682713878587,
  36598971210532979, 36982472315024205, 37887668648601885, 37524246922570309,
  37099990041105497, 46285539699720621, 36080087825258608, 41609145194916165,
  37913858182609576, 38861624652330060, 36901208149258249, 62136328862690750,
  44093285471576287, 51967733658606776, 36609812537835603, 37014023141297597,
  37552170473359380, 42558689760088904, 37358553357232242, 61801662607620463,
  37074406973139025, 37963964801786229, 37951810048848776, 39486873097208442,
  47168122683252113, 37564711726448643, 41554112781453432, 36031547597513026,
  37501696277211199, 41746282527738768, 39097500501661701, 41587968309279039,
  40840913154844708, 37000639976358993, 57299948999395414, 43576367874953375,
  36885918128275776, 51826818180811658, 38004577215406303, 61872005326319939,
  36916111577704511, 42485775099206789, 38582859464411256, 40550077387033205,
  57340335320883256, 36031546041427743, 38005925671350332, 50702252364544323,
  46129409715343458, 36031547597514527, 38004130032375987, 41746282527738179,
  38484504893052933, 51158446837791944, 40557247463803136, 46234417043195960,
  37887814327203894, 51124354259363164, 36426322349301885, 62118398142080192,
  36313425175783538, 56630358774479759, 46234473096515694, 46131678109392951,
  36031553658283807, 37055947624951868, 46320347469021767, 39288299294697474,
  38491738754861375, 43581291527565683, 51809165860999168, 38519346034909280,
  37894634348843637, 36210191268825113, 37099990041104643, 36134865531961773,
  38004577216823811, 41746282527738179, 39468834251462661, 38843624762904891
]

private def proofChunk27 : List ℕ := [
  36549321582024817, 57439480348632505, 39821623048415260, 50824035361243971,
  36423083742717991, 51141175821826901, 40550452718324032, 60272561699140164,
  36706913200273643, 61890016217195707, 40452149591269380, 52073589880552285,
  39198577960650964, 47236248334753901, 38653185919037514, 52091382357039477,
  36327865982374742, 38843624762571971, 39766011438549021, 51967736091359601,
  36742500539689107, 47097934323838360, 36997569885489305, 43591510010818878,
  38004577215185216, 41746282527738179, 39114602583283717, 38826775756704599,
  36551503603105801, 62012701395871161, 36722511851706498, 51950132660339581,
  38333863308326928, 41587963490083921, 37501696256698619, 37929818712615824,
  38378617118101684, 43576367875496021, 36132864382730560, 60219982696726587,
  36152415355533515, 57280436178659384, 37701411940927596, 51052671247320258,
  68100556729800825, 37313027943262268, 41712036547139411, 42630798495586389,
  41572424315707709, 41555477448009732, 41746274663925586, 36101941096999287,
  42472934037153971, 55451060706468208, 36885918128275885, 51826818180811658,
  36621057798815776, 51809163022349757, 36207907302529061, 40533712466614904,
  36176341092610050, 36242215005062942, 36099235598733319, 60307784069079246,
  50882068562395193, 50141415560509762, 36988267182163794, 46146414253844799,
  38386656778506286, 57562828060382393, 36338327122272299, 41746275116710742,
  37674492185684649, 41606545771692087, 38037055026364438, 42486652379178437,
  37971711572547711, 43577222762848513, 36044447892918799, 36379154687838342,
  40796285024901651, 36194102410314188, 51229533243926686, 36795775682484429,
  51967736091372380, 37706953331923164, 51052671720885442, 36137141872582879,
  55293154555441161, 38738517745604862, 40763273821590191, 38829124798793742,
  40656706007012121, 37814790747865099, 60042723910255401, 39657761554954485,
  46285705328436580, 39358702399246491, 56542940968996243, 36419021496295549
]

private def proofChunk28 : List ℕ := [
  62013439941401792, 47236102059999313, 36838045219907743, 37930672215635130,
  36132864082450686, 51036685404229691, 38105156379918440, 41700739660816548,
  69000239000124028, 57280433091966976, 36916111579408417, 62030573518085253,
  36516413453389872, 46320347670879106, 38116469477353474, 46250761466586201,
  38142617150150851, 56612712813173105, 36318089378506897, 51141177155612106,
  38785024277018797, 41587964598042943, 39182755424274705, 50894684603574855,
  43576360896291138, 36592675620652882, 51809165860998328, 37105073190610994,
  61889735211189702, 37509729070354459, 51018752103456204, 36868317577084950,
  42591194106203017, 39167869246472195, 61784093712695617, 37552076043214955,
  41693962464969544, 69003721225976669, 41676644900939776, 42508119540160603,
  46131681455898990, 46306321418745913, 57421084680976384, 36868317577405098,
  61099350645967753, 36087012700956731, 56612799811441010, 48052077470484771,
  46232382809866823, 37448009677944877, 40677678898303835, 40785560324354051,
  59358334763159552, 40277681264208228, 39406592349012231, 38850499398615846,
  36044449680876156, 41486869145872637, 49980771422974735, 40534724519696403,
  59393578207750146, 38918426399885383, 45282554287278609, 47081701171853569,
  36032484768806969, 39031306553876703, 62118400595493722, 42743713597519888,
  39476954046997113, 43583097404717376, 40513318405801758, 50912117905257283,
  38481446757077087, 41713215612214472, 36988267182276728, 60042724996423999,
  42261371119868056, 37930668923071559, 36069006563985542, 54891572965146949,
  43462148873641988, 46180944767597657, 40803495343519904, 38861745317528932,
  36718062475266084, 47097749711561597, 37887771059857499, 50243947209413189,
  36440350043736345, 50315292798485263, 50882065905922054, 50720454213169581,
  37710448710817793, 50912117964168386, 40416638869876753, 55295281809572163,
  43244342898452501, 42521844217384019, 36082046955395199, 47095530244907380
]

private def proofChunk29 : List ℕ := [
  41676335459059865, 43583011505375288, 36868317213886290, 51738960308792201,
  36124377526147185, 42486653268443195, 36700487487817906, 37947893046320315,
  38220184450625618, 37630325370706026, 38868931587044227, 51950135311130624,
  36546675672475682, 61696770865970617, 36084762000734280, 56419421002244468,
  42591533127651452, 49968760959348744, 68087226983799412, 45233437049088000,
  38730400416176147, 47182329327815289, 38890980665151612, 50122641075727761,
  42468586156988857, 37087097753149808, 36044449680876156, 40498586701854806,
  57227990362229571, 36426279546406936, 41676335655551829, 37006838454728917,
  37066782745396678, 40333144913719303, 57545141393021505, 36868317215643728,
  51809165861000073, 36069006563985542, 54891572965146949, 37483992183478363,
  41574273361458362, 36110900601079991, 46251972647272766, 41205874141884572,
  60290416880151336, 40134598488258583, 36187181639138087, 39919848423925859,
  37911603861193871, 42485817012348978, 56296421273101195, 36926935034788058,
  51181064064065643, 43583097404514626, 36188492853675806, 51738960308791456,
  37276356175337726, 57439478804956341, 36944081663469590, 57473821422561601,
  37443954587611191, 36978835442379119, 38388874013778013, 40796280800154809,
  36244464588653004, 56297771434758151, 36967995025258670, 37894635208581229,
  39468756872880235, 57336870921018456, 38345065485865022, 61890020638256469,
  37021673313147032, 49803682208098886, 40978979747348557, 50315295420293921,
  36139796195715523, 50139353732628489, 44070737796452868, 41700877082151435,
  68085448615125052, 50720462073759744, 37261624469682262, 57439478804956341,
  36944081663469590, 51738960308791617, 37006838454728917, 42485820292171206,
  38512465303281755, 37401014865004915, 68089012566024821, 37575423336383371,
  42591929510422897, 39715589283606531, 37911602753864852, 36539898650279975,
  38808443549235361, 43526753719574554, 50014610803452593, 41482382334772009
]

private def proofChunk30 : List ℕ := [
  40796280565787407, 40772382861910117, 45336499067173918, 36224606830868694,
  36521378903713879, 61872014171930053, 36727476652345364, 51633690635373437,
  37720825912371250, 50157627908298824, 38676799399395598, 37630460154756134,
  50162249223456776, 40796279440732960, 37295452668324093, 50882068846831709,
  47094952057659166, 36786627179739136, 61801599353244873, 36762816068069404,
  51950132861681100, 39766174830721040, 37894634348919153, 37131813510213683,
  56506609941540242, 38884169230880891, 47182334872731025, 41172605265840419,
  50245408382855975, 40101630057660507, 40765348194505773, 36224606017173784,
  68089012566024291, 44123530471670667, 36152053264813104, 36296365282928718,
  62156855493061034, 37261624469682260, 57439480348632245, 36756803453073536,
  49909393042619592, 37372683844372510, 50244094202870567, 36134394976751740,
  36064056091734025, 39360549290055771, 47147149577921147, 36515976722640978,
  50109469669272450, 36044447915002648, 41486869145872637, 40796281664215823,
  40858230468907264, 45267058035932464, 36576450552301732, 59111000338618894,
  47218038447071367, 37091581891408242, 69014154445910445, 36963957857771619,
  51992162334500955, 36053776963995422, 50720455572592467, 37261624469682262,
  57439481422212277, 36722116510574679, 37894637469348733, 36926489476429904,
  42557363403728014, 39550009204662343, 50883999324825671, 39556718220280132,
  52091846193015104, 68087224742932908, 40796281223804928, 37941337489768908,
  57545145167617209, 36715828944074963, 50120442014397309, 38217203918125132,
  36187179781103722, 37404183001612328, 47165967684160297, 51176468110366967,
  50882066791493692, 37839306127050526, 54891572965146947, 36296365113882636,
  62140044991064490, 36188510010245203, 57632942918490270, 36352278650904799,
  50316026298168088, 37964014819727397, 49806142700252040, 36182213447915546,
  50120443792953348, 45480345581734127, 50209907253567755, 40032720471498816
]

private def proofChunk31 : List ℕ := [
  47097750004788613, 42314636319291408, 38864815800446359, 38280604475974492,
  57298682764303559, 36055599544825856, 48133571424059219, 36651335476082899,
  62156855992017697, 36144864388800703, 37806281213538313, 50882066791493692,
  37839306127050526, 37066780308410691, 37777819761670144, 38826484789511051,
  36549321579364361, 62012701429439929, 36997303922219138, 51950132861680834,
  37437082957543440, 50824035143512492, 36335191491240015, 37034304227941206,
  36955891648137428, 36978836533070145, 38813767266181123, 56506614144138330,
  38730452225519928, 61099055023114873, 36217011510745502, 50122639036916346,
  40380878946908452, 36170207891645224, 41069200291281121, 40692737494416422,
  47220607154233434, 69014154445910860, 37823706823272450, 55452013772876099,
  37034309988313159, 62048056299952185, 36997741679015997, 50720456004764866,
  37603899055190033, 42485653674115391, 36046396848759420, 41606895747733331,
  39057428327303345, 55645125157593407, 36405629159618936, 51985763748113218,
  38803474943404286, 47220580265849520, 69014154445910860, 36029303846742018,
  56560755235774735, 38846287697287349, 41552779143383357, 38167004357754948,
  37102719470783579, 38808826300987635, 38827927420541783, 36192100904691954,
  46285242331691168, 54800140800450771, 43188817872052490, 37664965923272967,
  46131679207221830, 38861614083552041, 36679715545289133, 37894634348919577,
  36368073728104449, 36152046537146899, 36259789797878111, 50931402967331396,
  36516413592426534, 50001431092341634, 44068505055746104, 36099234495255051,
  41106626951833786, 45301134298201391, 36576422576294155, 37088013419067916,
  36046396848759420, 42538354071510867, 38512053153568950, 41746279570877045,
  44123530471790597, 38826696837166128, 36792657176713307, 62048053166623945,
  38062249581895721, 37947098842535105, 36458843854999607, 52055419522167625,
  36739820336402556, 47164865773176216, 36154682886633575, 47182333484533814
]

private def proofChunk32 : List ℕ := [
  39116999428225316, 50245410765727070, 39974387667556473, 41587964589419075,
  40187278941892701, 50315296128830229, 39338439748896774, 47221103927640066,
  42485979704521548, 38373961423884340, 40796284285813906, 36308785943380428,
  61876119250725290, 39952791021291540, 38843624540332191, 38062284099274777,
  51158769341826241, 36562008662374611, 50226347351546649, 37495924291691013,
  61221151069713296, 47217514280208462, 69014154445910860, 36946743615170562,
  41712637826038130, 36686881564221462, 41641542179399740, 47235545314668920,
  38991543033399070, 69014155789036624, 39695145377605634, 37947097210726560,
  42644370025478241, 36453151959980354, 36034269064028483, 38991543034269711,
  57280418781342800, 36892171382884460, 57562832937545150, 43893432832122964,
  51826818176584474, 37495889523920944, 51809164339807120, 48153001627756738,
  42485777095789664, 36815043158534334, 56649326411978137, 36084744362633365,
  68085442490464281, 40796281223804928, 36890874317210060, 57562832937545150,
  39962403406766164, 49961966316157036, 37690245191045147, 50316026734353192,
  36144726904447265, 61872003334287369, 36380666619259133, 56383385785877377,
  36084726398425459, 56612716135176564, 36863447146446929, 57439472903554500,
  37372683845253165, 54801722228773671, 68087232036130992, 69014157986494464,
  44123530472335362, 43523198922306608, 36810249437059096, 38843624762428825,
  38291051267868780, 49805291625299143, 37372683844372510, 50315293209387815,
  37489025797097512, 57561988318000589, 51183013832208478, 36116765809435432,
  50701917357094971, 49788654029160546, 36044450552436897, 38281507886032983,
  57439478662456519, 36566948285843491, 54891572965147417, 37401064866668735,
  62135958434411305, 36815154160894035, 45233437049088860, 36778019997628428,
  36064050132425493, 36493967947081756, 69014157986494525, 38654594075207682,
  51844812810345607, 38451562416998562, 49997994245919573, 38975747010400404
]

private def proofChunk33 : List ℕ := [
  40730524591239697, 36578665135882251, 50157209157820942, 36885918105606209,
  51053388875559818, 37043277173735446, 55609919457717329, 36981481181149429,
  41676784529525055, 39497172105933232, 55451060084653152, 50250680628859145,
  36978782708689990, 37102145027318079, 37997635803179071, 55715944986716995,
  40079940051998890, 41590464277006657, 37393025161375994, 50938861979204965,
  50250680628859145, 36486201499446342, 41746282527590461, 36981481180092421,
  36978835434002751, 37579633454618722, 42470303116304705, 68087233571523342,
  37894634348918784, 38058830812559488, 57298681019309249, 44123530473293854,
  36187181639138352, 36760599712581710, 61221154857328076, 36727476652269612,
  40763269866496893, 37260310223018441, 36120635319080117, 36080087522611208,
  62119130207310149, 37137628836689936, 45370411264781133, 39919848423925784,
  51985352755522703, 39049765550078055, 50138293681109851, 37623450577219734,
  45265993983254792, 38643737019056159, 61890019958432539, 39541823262953499,
  41607869677744974, 36152432187279597, 41625649714237494, 68997070417074470,
  46145912765968384, 40941991664683234, 36415939226765893, 68087235060500907,
  37894634348918784, 44123530471995615, 69014157848345648, 36225085694142490,
  57335066418180462, 38861234809499791, 36538978057579278, 37894634348920249,
  37650954690844694, 62136285724238685, 42590871742089256, 36044447913671083,
  36035600322672652, 57456896793635087, 36169561146986561, 56506608834246660,
  38305954661699707, 62100560366631822, 36655029211760754, 40710125778002721,
  46197287451449584, 46131696412250428, 41711236323905596, 38529679175600142,
  41623148956772673, 46131696411634083, 36046396847153419, 41746276018069331,
  36453733341190469, 41677058308725314, 50934311653765124, 36028804662291214,
  50315297261773071, 36242215005079558, 38808440398698503, 36349115743692926,
  50138293681191704, 37506575039994063, 37930672492551628, 36393259494653982
]

private def proofChunk34 : List ℕ := [
  42485778395272065, 36898596820234301, 42558688673717694, 39761501569656854,
  57227696580672380, 43848738734123050, 51158460980578570, 36363572652709889,
  41746278207584579, 38355964973406213, 36978835434122580, 39292843866069090,
  41676645983574335, 46144510170355780, 41643487509778492, 37526839682009205,
  68087234214522908, 37102151570294784, 37139879369504792, 37066780308411213,
  36249113591314432, 38861236867561479, 36187204029675534, 40763274270488734,
  37112383309475889, 37930674891695558, 36516086934235262, 52073587456181122,
  43389718314700815, 50138291894260870, 36559716013025302, 61872001799060664,
  42563203296665608, 51722849580226931, 36778019858006055, 54483553316365077,
  36822732178337868, 52055418385493451, 42321045346754692, 51141953949150615,
  38340546397319175, 55716447405853777, 40077705924438267, 47241745469022529,
  36502299987674910, 40796280791799869, 41487382723264972, 43560420719472648,
  37197054960040090, 43542246910694575, 47235080310217196, 36080087522608926,
  54891572965146949, 36363572648884236, 50315296048687427, 36139332415064075,
  60079429128308745, 36893125889362118, 62030577087479230, 38246341111865428,
  46290980458854829, 37496731144556571, 49961964771769232, 36559766739816513,
  61872001799060664, 36916111576408072, 42485775099206789, 36722555386298371,
  49909397639472568, 45478087711836224, 41607256483703312, 61871718335642292,
  36188509815439787, 57298036736430238, 36044449674958878, 36053639153051655,
  48133571424059219, 68081762108827648, 47235087523121152, 40500888780562442,
  38862071751836483, 36901208149258249, 62030577087479230, 36610267809202315,
  51826815563543997, 36793043702689809, 42558688669508444, 37826352818432050,
  55295281809572163, 36134358813368499, 36082096615194624, 38014772716765507,
  68081759993083909, 36028798809944122, 36035668996333342, 50313722966585345,
  36050804456556544, 36296347736867244, 43558261239748614, 36134351498399817
]

private def proofChunk35 : List ℕ := [
  55277397339019091, 69014205033873408, 36211590858104840, 43558262590675269,
  40521968553943180, 55506929648581454, 43033211756146697, 41552782930762047,
  39380934584885291, 41746343383400448, 37744636462766083, 36038203006501183,
  55626518323920896, 36102010373668864, 36137098914300479, 36033770624888659,
  38437440474185728, 41658296553299978, 36121697179539464, 36030024654008903,
  36214288079127383, 36035961037549628, 36407638912786442, 51070116089436162,
  38861139044294657, 50102609482094592, 36063982057949399, 36046389213592771,
  17670170738847
]

private def proofWords : List ℕ := 
  [proofChunk0, proofChunk1, proofChunk2, proofChunk3, proofChunk4, proofChunk5,
    proofChunk6, proofChunk7, proofChunk8, proofChunk9, proofChunk10, proofChunk11,
    proofChunk12, proofChunk13, proofChunk14, proofChunk15, proofChunk16, proofChunk17,
    proofChunk18, proofChunk19, proofChunk20, proofChunk21, proofChunk22, proofChunk23,
    proofChunk24, proofChunk25, proofChunk26, proofChunk27, proofChunk28, proofChunk29,
    proofChunk30, proofChunk31, proofChunk32, proofChunk33, proofChunk34, proofChunk35].flatten

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem unsat : ¬ FormulaSat formula :=
  checkW_sound formula (unpack 10 keyWords) 11 proofWords (by decide +kernel)

private theorem excludesSeven (h : HasCircuitSize 7 target 7) : False := by
  have h7 : HasCircuitSize 7 reordered 7 := relabel_size inputOrder target 7 h
  have h6 : HasCircuitSize 6 restricted6 6 := by
    apply gate_elim 6 reordered false 6 _ _ h7
    · exact ⟨fun i => i.val == 2, by decide⟩
    · exact ⟨fun i => i.val == 1 || i.val == 2, fun _ => false, by decide⟩
  have h5 : HasCircuitSize 5 restricted5 5 := by
    apply gate_elim 5 restricted6 false 5 _ _ h6
    · exact ⟨fun i => i.val == 2, by decide⟩
    · exact ⟨fun i => i.val == 1 || i.val == 2, fun _ => false, by decide⟩
  have h4 : HasCircuitSize 4 restricted4 4 := by
    apply gate_elim 4 restricted5 false 4 _ _ h5
    · exact ⟨fun i => i.val == 2, by decide⟩
    · exact ⟨fun i => i.val == 1 || i.val == 2, fun _ => false, by decide⟩
  rw [restricted_eq_core] at h4
  have impossible := size_of_unsat2 4 4 coreFn rows (by decide) unsat 4 h4
  omega

private theorem lower (t : ℕ) (h : HasCircuitSize 7 target t) : 8 ≤ t := by
  by_contra ht
  obtain ⟨C, hfanin, hsize, heval⟩ := h
  exact excludesSeven ⟨C, hfanin, by omega, heval⟩

end PEqualNP.Outside.V_meta_105420__k8

theorem PEqualNP.Outside.V_meta_105420__k8 :
  PEqualNP.MetaComplexity.HasCircuitSize 7
    (fun x : Fin 7 → Bool => (18446744069414584316 * 2 ^ 64 + 18446744056529682432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7
    (fun x : Fin 7 → Bool => (18446744069414584316 * 2 ^ 64 + 18446744056529682432 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 8 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_105420__k8.upper, PEqualNP.Outside.V_meta_105420__k8.lower⟩
