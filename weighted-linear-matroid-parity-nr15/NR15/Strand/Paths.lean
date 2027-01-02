import NR15.Strand.Branch

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strand

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Middle NR53.Wedge NR15.Ridge Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n t d k H : ℕ} {root a : Fin n → Fin n}
  {h : Fin n → Pile F} {i j l m : Fin n} {L : Set (Fin n)}
  {K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {u : Fin n → Fin n → F} {p : Fin n → ℤ} {χ : Fin n → Bool}
  {c c' : Deck F n} {f : Set (Fin n) → ℕ} {P : Mouth.Scale}

theorem twins (r : Phys.Tree K root h l L u) (e : i ∈ L) (v : root i = root j)
    (b : t ≤ (h i).2.1) :
    t ≤ (h j).2.1 ∧ Ridge.head l (h j) j t = Ridge.head l (h i) i t := by
  induction r generalizing t with
  | leaf a _ z =>
    have : t = 0 := Nat.eq_zero_of_le_zero (b.trans_eq (z i e))
    subst t; exact ⟨Nat.zero_le _,rfl⟩
  | @node h l L u v₀ D a y o g w _ _ ih =>
    cases t with
    | zero => exact ⟨Nat.zero_le _,rfl⟩
    | succ t =>
      have q : D.pin j = D.pin i := (w _ (y _ e)).closed _ rfl _ v
      have e' := o _ (y _ e) (show j ∈ D.cell (D.pin i) from q)
      rw [size_step g e] at b
      have m := Nat.le_of_succ_le_succ b
      obtain ⟨m',s⟩ := ih _ (y _ e) rfl m
      rw [size_step g e',head_step (g.from_old i e) (g.head i e) m,
        head_step (g.from_old j e') (g.head j e') m',q]
      exact ⟨Nat.succ_le_succ m',s⟩

structure Nested (c : Deck F n) (root : Fin n → Fin n) : Prop where
  down : ∀ i t, t ≤ high c i → ∀ d ≤ t, zone c t i ⊆ zone c d i
  pair : ∀ i t, t ≤ high c i → ∀ j, root i = root j → j ∈ zone c t i

theorem nest (r : Roots root c.pin χ p c.pole K M) : Nested c root := by
  constructor
  · intro i t b d u j e
    have g := (Leaflet.aligned r).agree e.1 b e.2
    refine ⟨u.trans e.1,?_⟩
    have v := e.2
    unfold tip at v ⊢
    rw [g] at v ⊢
    exact path (r.trees _ (r.fixed i)) rfl g b e.1 v u
  intro i t b j e
  have a := r.trees _ (r.fixed i)
  have g : c.pin j = c.pin i := a.closed _ rfl _ e
  change t ≤ high c j ∧ Ridge.head (c.pin j) _ _ t = _
  rw [g]
  exact twins a rfl e b


end NR15.Strand
