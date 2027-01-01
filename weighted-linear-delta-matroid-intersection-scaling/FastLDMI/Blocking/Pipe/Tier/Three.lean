import FastLDMI.Blocking.Pipe.Tier.Starting

/-! A successful local restoration test cannot contain three zero columns. The argument is valid in characteristic two. -/

namespace FastLDMI.Blocking.Tree.Tier
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Micro Arms Arms.Dag Polar Finset
open MM (Result Bound tabulate)
open MM.Schur (Sq Rect Flags mask compact)
open Control Numeric Numeric.Power
open scoped Matrix symmDiff
noncomputable section


variable {K V : Type} [Field K] [DecidableEq V] [Fintype V]
  {A B C D E : Matrix V V K} {W X Y Q S T H : Finset V} {i j u v : V}

open Arms.Restore
namespace Defect
variable {s : Latch V} {g : V → V} {b : Site V K} {f y : V → K}
  {c d e : K} {k : V} {z : Finset V → ℕ} {M : ℕ}

def Blank (A : Matrix V V K) (Y : Finset V) (i : V) :=
  i ∈ Y ∧ ∀ j ∈ Y, A j i = 0

theorem three (a : Blank A Y i) (b : Blank A Y j) (r : Blank A Y k)
    (h : i ≠ j) (l : i ≠ k) (t : j ≠ k) (u : Arms.separated A Y f y)
    (p : f i*c + f j*d + f k*e = 0) (q : y i*c + y j*d + y k*e = 0) :
    c=0 ∧ d=0 ∧ e=0 := by
  let m : V → K := Pi.single i c + Pi.single j d + Pi.single k e
  have g : Null A Y m := by
    constructor
    · intro x n
      have v : x ≠ i := fun g => n (g ▸ a.1)
      have w : x ≠ j := fun g => n (g ▸ b.1)
      have z : x ≠ k := fun g => n (g ▸ r.1)
      simp [m,Pi.single_apply,v,w,z]
    intro x n
    change A x ⬝ᵥ m = 0
    simp [m,dotProduct_add,dotProduct_single,a.2 x n,b.2 x n,r.2 x n]
  have e := u m g (by simpa only [m,dotProduct_add,dotProduct_single] using p)
    (by simpa only [m,dotProduct_add,dotProduct_single] using q)
  exact ⟨by simpa [m,Pi.single_apply,h,l] using congrFun e i,
    by simpa [m,Pi.single_apply,h.symm,t] using congrFun e j,
    by simpa [m,Pi.single_apply,l.symm,t.symm] using congrFun e k⟩

end Defect

end
end FastLDMI.Blocking.Tree.Tier
