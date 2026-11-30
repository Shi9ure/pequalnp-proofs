import PEqualNP.Defs
import Mathlib.Data.Fintype.EquivFin

namespace PEqualNP.Outside.L_lib_3091

private abbrev Name (n : ℕ) := Bool × Fin n
private abbrev Tagged (n : ℕ) := Name n × Bool

private def base {n : ℕ} (A : Set (Fin n × Fin n)) (u v : Name n) : Prop :=
  if u.1 = v.1 then u.2 ≤ v.2 else
  if u.1 = false then (u.2, v.2) ∈ A else (v.2, u.2) ∉ A

private def extension {n : ℕ} (A : Set (Fin n × Fin n)) : Set (Tagged n × Tagged n) :=
  {p | p.1.2 = p.2.2 ↔ base A p.1.1 p.2.1}

private def flipTag {n : ℕ} (z : Tagged n) : Tagged n := (z.1, !z.2)

private def Covers {n : ℕ} (Q : Set (Tagged n × Tagged n)) (r : ℕ) : Prop :=
  ∃ U V : Fin r → Set (Tagged n), ∀ x y : Tagged n,
    (x, y) ∈ Q ↔ ∃ i, x ∈ U i ∧ y ∈ V i

private theorem diagonalBase {n : ℕ} (A : Set (Fin n × Fin n)) (u : Name n) :
    base A u u := by
  simp [base]

private theorem oppositeBase {n : ℕ} (A : Set (Fin n × Fin n))
    {u v : Name n} (hne : u ≠ v) : base A u v ↔ ¬ base A v u := by
  classical
  by_cases h : u.1 = v.1
  · have idx : u.2 ≠ v.2 := fun eq => hne (Prod.ext h eq)
    unfold base
    rw [if_pos h, if_pos h.symm]
    exact ⟨fun huv hvu => idx (le_antisymm huv hvu),
      fun hvu => (le_total u.2 v.2).resolve_right hvu⟩
  · have hrev : v.1 ≠ u.1 := Ne.symm h
    unfold base
    rw [if_neg h, if_neg hrev]
    by_cases hu : u.1 = false
    · have hv : v.1 ≠ false := fun eq => h (hu.trans eq.symm)
      simp [hu, hv]
    · have hv : v.1 = false := by
        by_contra hn
        exact h ((Bool.eq_true_of_not_eq_false hu).trans (Bool.eq_true_of_not_eq_false hn).symm)
      simp [hu, hv]

private theorem diagonal {n : ℕ} (A : Set (Fin n × Fin n)) (z : Tagged n) :
    (z, z) ∈ extension A := by
  change (z.2 = z.2 ↔ base A z.1 z.1)
  simp [diagonalBase]

private theorem noCross {n : ℕ} (A : Set (Fin n × Fin n))
    {x y : Tagged n} (hne : x ≠ y) :
    ¬ ((x, y) ∈ extension A ∧ (y, x) ∈ extension A) := by
  rintro ⟨hxy, hyx⟩
  change (x.2 = y.2 ↔ base A x.1 y.1) at hxy
  change (y.2 = x.2 ↔ base A y.1 x.1) at hyx
  by_cases h : x.1 = y.1
  · apply hne
    refine Prod.ext h (hxy.mpr ?_)
    rw [h]
    exact diagonalBase A _
  · have opposite := oppositeBase A h
    by_cases eq : x.2 = y.2
    · exact opposite.mp (hxy.mp eq) (hyx.mp eq.symm)
    · have hy : ¬ base A y.1 x.1 := fun hb => eq (hyx.mpr hb).symm
      exact eq (hxy.mpr (opposite.mpr hy))

private theorem flipColumn {n : ℕ} (A : Set (Fin n × Fin n)) (x y : Tagged n) :
    (x, flipTag y) ∈ extension A ↔ (x, y) ∉ extension A := by
  classical
  rcases x with ⟨u, a⟩
  rcases y with ⟨v, b⟩
  cases a <;> cases b <;> simp [flipTag, extension]

private theorem flipRow {n : ℕ} (A : Set (Fin n × Fin n)) (x y : Tagged n) :
    (flipTag x, y) ∈ extension A ↔ (x, y) ∉ extension A := by
  classical
  rcases x with ⟨u, a⟩
  rcases y with ⟨v, b⟩
  cases a <;> cases b <;> simp [flipTag, extension]

private theorem cardTagged (n : ℕ) : Fintype.card (Tagged n) = 4 * n := by
  simp [Tagged, Name] <;> omega

private theorem coverLower {n r : ℕ} (A : Set (Fin n × Fin n))
    (h : Covers (extension A) r) : 4 * n ≤ r := by
  classical
  obtain ⟨U, V, coverage⟩ := h
  let index (z : Tagged n) : Fin r := Classical.choose ((coverage z z).mp (diagonal A z))
  have member (z : Tagged n) : z ∈ U (index z) ∧ z ∈ V (index z) :=
    Classical.choose_spec ((coverage z z).mp (diagonal A z))
  have injective : Function.Injective index := by
    intro x y eq
    by_contra hne
    apply noCross A hne
    have yu : y ∈ U (index x) := by simpa only [eq] using (member y).1
    have yv : y ∈ V (index x) := by simpa only [eq] using (member y).2
    exact ⟨(coverage x y).mpr ⟨index x, (member x).1, yv⟩,
      (coverage y x).mpr ⟨index x, yu, (member x).2⟩⟩
  simpa only [cardTagged, Fintype.card_fin] using
    Fintype.card_le_of_injective index injective

private theorem coverRows {n r : ℕ} (Q : Set (Tagged n × Tagged n))
    (h : 4 * n ≤ r) : Covers Q r := by
  classical
  have hc : Fintype.card (Tagged n) ≤ r := by simpa only [cardTagged] using h
  let encode := Fintype.equivFin (Tagged n)
  let index (x : Tagged n) : Fin r := Fin.castLE hc (encode x)
  have injective : Function.Injective index := by
    intro x y eq
    apply encode.injective
    exact Fin.ext (congrArg (fun i : Fin r => i.val) eq)
  refine ⟨fun i => {x | index x = i}, fun i => {y | ∃ x, index x = i ∧ (x, y) ∈ Q}, ?_⟩
  intro x y
  change (x, y) ∈ Q ↔ ∃ i : Fin r, index x = i ∧ ∃ z, index z = i ∧ (z, y) ∈ Q
  constructor
  · intro hxy
    exact ⟨index x, rfl, x, rfl, hxy⟩
  · rintro ⟨i, hxi, z, hzi, hzy⟩
    have hz : z = x := injective (hzi.trans hxi.symm)
    simpa only [hz] using hzy

private theorem transportComplement {n r : ℕ} (A : Set (Fin n × Fin n))
    (h : Covers (extension A)ᶜ r) : Covers (extension A) r := by
  classical
  obtain ⟨U, V, coverage⟩ := h
  refine ⟨U, fun i => {y | flipTag y ∈ V i}, ?_⟩
  intro x y
  change (x, y) ∈ extension A ↔ ∃ i, x ∈ U i ∧ flipTag y ∈ V i
  rw [← coverage x (flipTag y)]
  change (x, y) ∈ extension A ↔ (x, flipTag y) ∉ extension A
  rw [flipColumn]
  exact not_not.symm

private theorem main (n : ℕ) (A : Set (Fin n × Fin n)) :
    (∀ z : Tagged n, ∀ u : Name n,
      (((z, (u, true)) ∈ extension A) ↔ (z, (u, false)) ∉ extension A) ∧
      ((((u, true), z) ∈ extension A) ↔ ((u, false), z) ∉ extension A)) ∧
    ∀ Q : Set (Tagged n × Tagged n), Q = extension A ∨ Q = (extension A)ᶜ →
      ∀ r : ℕ, Covers Q r ↔ 4 * n ≤ r := by
  refine ⟨?_, ?_⟩
  · intro z u
    exact ⟨flipColumn A z (u, false), flipRow A (u, false) z⟩
  · intro Q hQ r
    refine ⟨?_, coverRows Q⟩
    intro h
    rcases hQ with rfl | rfl
    · exact coverLower A h
    · exact coverLower A (transportComplement A h)

end PEqualNP.Outside.L_lib_3091

theorem PEqualNP.Outside.L_lib_3091 :
∀ n : ℕ, ∀ A : Set (Fin n × Fin n),
  let W := Bool × Fin n
  let Z := W × Bool
  let B := fun (u v : W) =>
    if u.1 = v.1 then u.2 ≤ v.2 else
    if u.1 = false then (u.2, v.2) ∈ A else (v.2, u.2) ∉ A
  let D : Set (Z × Z) := {p | (p.1.2 = p.2.2 ↔ B p.1.1 p.2.1)}
  (∀ z : Z, ∀ u : W,
    (((z,(u,true)) ∈ D) ↔ (z,(u,false)) ∉ D) ∧
    ((((u,true),z) ∈ D) ↔ ((u,false),z) ∉ D)) ∧
  ∀ Q : Set (Z × Z), Q = D ∨ Q = Dᶜ → ∀ r : ℕ,
    (∃ U V : Fin r → Set Z, ∀ x y : Z,
      (x,y) ∈ Q ↔ ∃ i, x ∈ U i ∧ y ∈ V i) ↔ 4*n ≤ r := by
  intro n A
  exact PEqualNP.Outside.L_lib_3091.main n A
