import Rank2.Meso.Tools

/-! Recover the compact resolvent from the changed coordinates and the corresponding columns of the feedback matrix. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer

namespace Strip

variable {d n p m s h w M N B G c t : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
  {L : Matrix (Fin n) (Line s) K} {E : Matrix (Line m) (Line s) K}
  {R : Matrix (Line s) (Fin p) K} {T : Mid s K} {α : Fin s → K}
  {a : Tools m n p s}

def diagonal (m n p s : ℕ) : Code (Input m n p s) (Mat (Line s) (Line s)) :=
  matrix fun i j => if i = j then .atIdx .fst i.1 else .lit false

def principal (σ : Fin s ↪ Fin m) (n p : ℕ) :
    Code (Input m n p s) (Mat (Line s) (Line s)) :=
  matrix fun i j => Code.get (.seq .snd (.seq .snd .fst)) (Bundle.atLine σ i) j

def inverseStep (a : Tools m n p s) (σ : Fin s ↪ Fin m) :
    Code (Input m n p s) (Mat (Line s) (Line s)) :=
  let Δ := diagonal m n p s
  let C := principal σ n p
  let D := Code.call Code.minusM (Merge.ident (Line s) _) (Code.call a.square C Δ)
  Code.call a.square Δ ((D.seq a.den).seq .snd)

theorem diagonal_ok (hα : Stage.Bounded g h α) (L : Matrix (Fin n) (Line s) K)
    (E : Matrix (Line m) (Line s) K) (R : Matrix (Line s) (Fin p) K) :
    Cost g (diagonal m n p s) (α,L,E,R) (scales α)
      (matCost (Fintype.card (Line s)) (Fintype.card (Line s)) 2) (h+h+3) := by
  let u : Input m n p s K := (α,L,E,R)
  have hu : Cost g (.fst : Code (Input m n p s) (Point s)) u α 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hα⟩
  apply Cost.matrix
  intro i j
  rw [scales,Matrix.diagonal_apply]
  split
  · exact (hu.get i.1).weaken le_rfl (by omega)
  · exact (Cost.lit g u false).weaken (by omega) (by omega)

theorem principal_ok (σ : Fin s ↪ Fin m) (hE : Small g h E) (α : Fin s → K)
    (L : Matrix (Fin n) (Line s) K) (R : Matrix (Line s) (Fin p) K) :
    Cost g (principal σ n p) (α,L,E,R) (E.submatrix (Bundle.atLine σ) id)
      (matCost (Fintype.card (Line s)) (Fintype.card (Line s)) 4) h := by
  have he : Cost g (.seq .snd (.seq .snd .fst) :
      Code (Input m n p s) (Mat (Line m) (Line s))) (α,L,E,R) E 0 h :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hE⟩
  apply Cost.matrix
  intro i j
  exact he.cell _ _

def invHeight (M N B G h : ℕ) := Merge.displaceH M (2*N) B G h

theorem inverseStep_ok (ha : Ready a M N w B G) (hα : Stage.Bounded g h α) (hE : Small g h E)
    (hr : Resolves (E.submatrix (Bundle.atLine σ) id) (scales α) T)
    (L : Matrix (Fin n) (Line s) K) (R : Matrix (Line s) (Fin p) K) :
    Cost g (inverseStep a σ) (α,L,E,R) T (65*(M*N)+3*w) (invHeight M N B G h) := by
  have ht := ha.width
  have hi := ht.trans ha.le
  have hd := diagonal_ok hα L E R
  have hc := principal_ok σ hE α L R
  have hI := Merge.identity (I := Line s) g (A := Input m n p s) (α,L,E,R)
  have hu := hI.matSub (hc.matMul hd ha.square hi hi hi)
  have hv := hd.matMul (Merge.inverse hu ha.den (ht.trans (by omega)) hr.regular) ha.square hi hi hi
  rw [← hr.res_eq]
  refine hv.weaken ?_ le_rfl
  unfold Cost.plusW
  have hi₁ := Merge.area_bound ha.pos (Or.inl ⟨ht,hi⟩) ha.le (by decide : 1 ≤ 9)
  have hi₂ := Merge.area_bound ha.pos (Or.inl ⟨ht,hi⟩) ha.le (by decide : 2 ≤ 9)
  have hi₄ := Merge.area_bound ha.pos (Or.inl ⟨ht,hi⟩) ha.le (by decide : 4 ≤ 9)
  have hi₉ := Merge.area_bound ha.pos (Or.inl ⟨ht,hi⟩) ha.le (by decide : 9 ≤ 9)
  omega

end Strip
end Rank2.Meso
