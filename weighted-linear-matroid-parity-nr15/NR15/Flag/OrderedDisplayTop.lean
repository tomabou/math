import NR15.Flag.OrderedOnZone
import NR15.Flag.OrderedRootView

/-! Top-level candidate contacts with the physically trimmed
representatives. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags NR15.Tier.Tree
open NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}
  [DecidableEq H] [Fintype (Pillar R f)]
  (q : Source A w J S τ C s z)
  (c : Branched.Chart A w J S L z R P f m g)
  (unique : NoNeutral A w L J S)


namespace Row
variable (d : Pillar R f → Ledger F n (Fin p))


def display (X : ∀ i, Fin (d i).n → Fin n → F) : Keys d → Fin n → F
  | .inl (.inl j) => axis F j
  | .inl (.inr i) => axis F (base R f i)
  | .inr ⟨_,none⟩ => 0
  | .inr ⟨i,some j⟩ => X i j

variable {d} (t : Registered q c Q) (h₀ : Valid d Q z)
    {V : Type} [AddCommGroup V] [Module F V] {B : Wedge.Form F V}
    {E : (Fin n → F) →ₗ[F] V} (a : Shadow.Remote B E R)
    {X : ∀ i, Fin (d i).n → Fin n → F}
    (showing : ∀ i, Shadow.Shows R (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1)
      i.val (d i) (X i))

include c in
theorem legal :
    Wedge.Legal (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1) (matrixForm D.form) := by
  intro i j h
  rw [matrix_at] at h
  refine ⟨c.stack.root.pair i j h,?_⟩
  have k := c.stack.root.data.color i j h
  unfold Front.paint
  rw [k]
  split <;> simp_all

include showing in
theorem shown (u : Keys d) :
    display d X u ∈ zone F (grove R (whereAt d u)) ∧
      Shadow.Below (evalAt n z.1.1.2) (priceAt d z u) (display d X u) (value d u) := by
  have v (j : Fin n) : Shadow.Below (evalAt n z.1.1.2) (z.1.1.2 j.val) (axis F j) (axis F j) := by
    apply Shadow.Below.same
    intro i h
    have e : i = j := by_contradiction fun m => h (by simp [axis,m])
    subst i; rfl
  rcases u with (j|j)|⟨j,_|i⟩
  · exact ⟨atom rfl,v j⟩
  · exact ⟨atom (R.own _),v _⟩
  · exact ⟨zero_mem _,Shadow.Below.same (fun _ h => (h rfl).elim)⟩
  exact ⟨(showing j).here i,(showing j).aligned i⟩

include showing t h₀ a in
theorem display_read (u v : Keys d) :
    contact d z u v =
      if whereAt d u = whereAt d v ∨ priceAt d z u + priceAt d z v ≠ 0 then 0
      else B.val (E (display d X u)) (E (display d X v)) := by
  rw [read _ _ t h₀ a]
  split
  · rfl
  next p =>
    push Not at p
    exact Shadow.same_value a (legal c) p.1 (shown showing u).1 (shown showing v).1
      (shown showing u).2 (shown showing v).2 p.2

end Row
end NR15.Flag.Ordered
