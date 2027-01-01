import FastLDMI.Blocking.Pipe.Tier.Revision

/-! Read the two physical correction factors at the row and column addresses of surviving slots. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section

variable {K : Type} [Field K] [DecidableEq K]
  {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
  {θ : MM.Kernels} {u v : Fin N} {A B : Sq K N} {S P T R U H : Finset (Fin N)}

variable {X Y : Group N K} {stack list₀ : List (Group N K)}
  {g : Fin N → Fin N} {z₀ z₁ : Physical N K} {p₀ : Fin N → K} {F : TF.Book (Fin N) K n}
  {axis : Axis (Fin N)}

open Group

variable {lo hi p r₀ : ℕ} {D E : List (Zone N K)} {ll rr : List (Group N K)}
  {W : Zone N K} {z₂ : Physical N K}

variable {i j : Fin N} {F : Table N K} {l₀ r₀ : Fin N → K}
  {a₀ : RequestArm N K} {as₀ bs₀ : List (RequestArm N K)}
  {xs ys zs : List (Fin N)}

variable {pkt : Physical.Packet K N} {D₀ : Finset (Fin N)} {B₁ B₂ : Sq K N}
  {Z : Table N K}

variable {z₃ : Physical N K} {B₃ : Sq K N} {tail : List (Group N K)} {b₁ b₂ t₁ t₂ : ℕ}

variable {s : Latch (Fin N)}
variable {V D₁ D₂ : Finset (Fin N)} {z₄ : Physical N K}
  {sheet : Sheet N} {items : List (Record N K)}

namespace Change
open Matrix

def left (sheet : Sheet N) (R : Finset (Fin N)) (pkt : Physical.Packet K N) :
    Rect K N pkt.size :=
  Matrix.of fun i j => if i ∈ R then pkt.update.left (sheet i).row.site j else 0

def right (sheet : Sheet N) (R S : Finset (Fin N)) (pkt : Physical.Packet K N) :
    Rect K pkt.size N :=
  Matrix.of fun i j => if j ∈ R ∧ j ∉ S then pkt.update.right i (sheet j).col.site else 0

def difference (sheet : Sheet N) (R S : Finset (Fin N)) (pkt : Physical.Packet K N) :=
  left sheet R pkt * right sheet R S pkt

theorem idle_row (i₀ : i ∉ R) :
    difference sheet R S pkt i j = 0 := by
  simp [difference,Matrix.mul_apply,left,i₀]

theorem absent (j₀ : j ∉ R \ S) :
    difference sheet R S pkt i j = 0 := by
  simp only [mem_sdiff] at j₀
  simp [difference,Matrix.mul_apply,right,j₀]

theorem physical (v : Physical.Valid z₀ A pkt.index pkt.update) (i : Fin N)
    (h : z₀.Holds j p₀) :
    A i ⬝ᵥ p₀ + (pkt.update.left * pkt.update.right) i j =
      Patch.corrected A pkt i ⬝ᵥ p₀ := by
  have r : Patch.corrected A pkt * z₀.coeff =
      A*z₀.coeff + pkt.update.left * pkt.update.right := by
    simp only [Patch.corrected,MM.Schur.correction,Matrix.add_mul,v.left,v.right,Matrix.mul_assoc]
  have m : (fun u => z₀.coeff u j) = p₀ := funext h
  have x := congrArg (fun M : Sq K N => M i j) r.symm
  simp only [Matrix.add_apply,Matrix.mul_apply] at x
  rw [←m]
  exact x

theorem selected (v : Physical.Valid z₀ A pkt.index pkt.update)
    (a : i ∈ R) (b : j ∈ R \ S) (h : z₀.Holds (sheet j).col.site p₀) :
    A (sheet i).row.site ⬝ᵥ p₀ + difference sheet R S pkt i j =
      Patch.corrected A pkt (sheet i).row.site ⬝ᵥ p₀ := by
  have e : difference sheet R S pkt i j =
      (pkt.update.left * pkt.update.right) (sheet i).row.site (sheet j).col.site := by
    simp [difference,left,right,Matrix.mul_apply,a,mem_sdiff.mp b]
  rw [e]
  exact physical v _ h

end Change

end
end FastLDMI.Blocking.Tree.Tier
