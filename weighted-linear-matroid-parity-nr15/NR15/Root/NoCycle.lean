import NR15.Root.Subsets

/-! A real root execution never presents an internal neutral move. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR53.Branched NR53.Skew NR53.Wedge Finset Matrix Tags Schur
variable {F J : Type} [Field F] [Fintype J] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ}
  {n r l : ℕ} {S T U : Selection r} {Z : Finset (Fin n)}
  {M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F}
  {z : Depot F} {m : Fin n → Fin n} {g : ↥S → Fin n}
  {f : Fin n → Prop} {d : Mem ℕ}
  {V : Type} [AddCommGroup V] [Module F V]
  {u : ∀ i,Y i → V} {test : Selection r → (J → V) → F}

variable (v : Models M m g o u test) (h : Slots.First rank o)
  (pins : Pins f m g d) (initial : Slots.Maximal (test S) u rank o)
  (p : Machine M m g rank o T a l)
include v h pins initial p

theorem Machine.noCycle : NoCycle (remaining M o a (axes m g T)) rank o a := by
  obtain ⟨st,_,old⟩ := (p.steps v h pins initial).progress
  intro b rise hit
  apply old.top b rise
  apply (v.advance h st (Subset.refl T) old.valid rise).mp
  rw [Units.more,sdiff_self]
  exact hit

theorem Machine.form {χ : Plain (Fin n) Y → Bool} (alt : Alt M) (gr : Graded M χ Bool.not) :
    Alt (remaining M o a (axes m g T)) ∧
    Graded (remaining M o a (axes m g T)) (color χ) Bool.not := by
  obtain ⟨st,_,old⟩ := (p.steps v h pins initial).progress
  have r := (v _ st _).mp old.valid
  exact ⟨residual_alt (alternating alt) r,residual_grade (graded gr) (fun q => Bool.not_not q) r⟩

theorem Machine.discard {χ : Plain (Fin n) Y → Bool} (alt : Alt M) (gr : Graded M χ Bool.not)
    (st : U ⊆ T) (rise : Slots.Weak rank a b) (ok : test U (Slots.evaluate u b) ≠ 0)
    {i : J} (change : a i ≠ b i) :
    ∃ c, Slots.Weak rank a c ∧ c i = b i ∧ (∀ j, c j = a j ∨ c j = b j) ∧
      ∃ Z ⊆ Units.pending m g T, Z.card = 2 ∧ Accepted M o a c (axes m g T) Z := by
  obtain ⟨s,_,old⟩ := (p.steps v h pins initial).progress
  obtain ⟨a₁,b₁⟩ := p.form v h pins initial alt gr
  obtain ⟨c,k,e,q,Z,y,t,m⟩ :=
    project a₁ b₁ (p.noCycle v h pins initial) rise
      ((v.advance h s st old.valid rise).mpr ok) change
  exact ⟨c,k,e,q,Z,y.trans (Units.available ..),t,m⟩

end NR15.Root.Board
