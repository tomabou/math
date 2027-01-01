import FastLDMI.Tier.Rewrite.Pair

/-! # Recovering a regular pair in the new physical coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse
variable {d : Axis V} {z : Traverse.State V K} {θ : V → V}
  {H₀ : Matrix V V K} {O : Polar.Change V K}
  {G : Batch.Deck V K}

variable {R W X : Matrix V V K}

namespace Selected
variable (g : Selected S C P Y h q p M N X L R J B D)
include g


omit g in
def revised (m : V → V) (D : Finset V) (h : V) (R : Matrix V V K) :=
  if h ∈ D then invPair m R else R

theorem unit_new (s : Span C a) :
    IsUnit ((revised S.book.mate D h R).submatrix a a).det := by
  rw [revised]; split
  · rw [g.duo.inverse s (g.unit s)]
    exact dual_unit _ (g.unit s)
  exact g.unit s

theorem twisted (s : Span C a) :
    turn K (pull a D) * basis (R.submatrix a a) * turn K (pull a D) =
      basis ((revised S.book.mate D h R).submatrix a a) := by
  rw [revised]
  split
  next t =>
    rw [full_pull s (fun i b => (g.full i b).mpr t),g.duo.inverse s (g.unit s)]
    exact dual _ (g.unit s)
  next t =>
    rw [empty_pull s (fun i b => mt (g.full i b).mp t),one_turn,Matrix.one_mul,Matrix.mul_one]

theorem coord (s : Span C a) :
    block a N =
      slide (B.submatrix a a) * basis ((revised S.book.mate D h R).submatrix a a) := by
  rw [g.map s,same_pull s g.active,pair_map s g.atom g.old,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (slide _) (slide _),slide_mul,neg_add_cancel,slide_zero,
    Matrix.mul_one,Matrix.mul_assoc,Matrix.mul_assoc,←Matrix.mul_assoc (turn _ _),g.twisted s]

theorem replace (w : ∀ i j, C i → C j → W i j = revised S.book.mate D h R i j)
    (v : ∀ i, C i → Z.owner i = none) (b : Alt B) :
    Back S C P q Z h p N (.pair W B) := by
  classical
  let A := part C W
  have r : ∀ i j, C i → C j → A i j = W i j := fun _ _ u y => if_pos ⟨u,y⟩
  have y {U : Type} [Fintype U] [DecidableEq U] {a : U → V} (s : Span C a) :
      A.submatrix a a = (revised S.book.mate D h R).submatrix a a :=
    Matrix.ext fun i j => (r _ _ (s.mem i) (s.mem j)).trans (w _ _ (s.mem i) (s.mem j))
  have t {U : Type} [Fintype U] [DecidableEq U] {a : U → V} (s : Span C a) :
      IsUnit (A.submatrix a a).det := y s ▸ g.unit_new s
  have c {U : Type} [Fintype U] [DecidableEq U] {a : U → V} (s : Span C a) :
      B.submatrix a a = Table.inBasis (A.submatrix a a) (-((backing A B).submatrix a a)) :=
    contact s (part_split C W) (t s) B
  refine ⟨0,g.together,g.balanced,.pair (X:=backing A B) (L:=A)
    ⟨v,fun _ _ => rfl,backing_alt A b,?_⟩
    ⟨g.duo.two,g.duo.ne,g.duo.invol,g.parity,g.new_amount,r,t,c,?_⟩⟩
  · intro U _ _ a s
    rw [as_basis (t s),←c s,y s,g.coord s]
  intro i j a d n
  exact (g.legal (Span.subtype C)).2 (i:=⟨i,a⟩) (j:=⟨j,d⟩) n


end Selected

end
end FastLDMI.Tier.Rewrite
