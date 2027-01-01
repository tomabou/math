import FastLDMI.Audit.LiveMM.Product
import FastLDMI.Audit.MatrixLoops.Panel

/-! Tall products include one paid bank selection for each output panel. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur
open TimeSplit (blocks)
open MatrixLoops.Panels (cutRows link)

variable {F : Type} [Field F] {m n p : ℕ}

def block (d : Bank) (b : ℕ) (X : Rect F n m) (Y : Rect F m p) (k : ℕ) :=
  let u := cutRows b X k
  let y := bank d b u.value Y
  Result.mk y.value (1+1+1+u.cost+1+y.cost)

def panels (d : Bank) (X : Rect F n m) (Y : Rect F m p) :=
  let b := TimeSplit.width m p
  let z := MatrixLoops.table (Bound.given (blocks n b))
    (fun k => block d b X Y k.val) (fun _ => none)
  let a := link (n := n) (TimeSplit.width_pos m p) z.value
  Result.mk a.value (1+1+1+1+1+1+1+1+z.cost+1+a.cost)

theorem panels_exact (d : Bank) (X : Rect F n m) (Y : Rect F m p) :
    panels d X Y = TimeSplit.run d X Y := by
  rw [← MatrixLoops.Panels.run_exact]
  simp only [panels,block,bank_exact,MatrixLoops.Panels.run,MatrixLoops.Panels.all,
    MatrixLoops.Panels.block,MatrixLoops.bank_exact]

theorem panels_paid (d : Bank) (g : d.Good) (X : Rect F n m) (Y : Rect F m p) :
    let b := TimeSplit.width m p
    let i := Bank.choose d.steps b m
    panels d X Y = ⟨X * Y,TimeSplit.time d F n m p⟩ ∧
      blocks n b * (i.cost+3+Coefficients.fee (d.seeds i.value).tables) ≤
        (panels d X Y).cost := by
  dsimp only
  rw [panels_exact]
  exact ⟨TimeSplit.run_eq g _ _, MatrixLoops.Panels.run_paid _ _ _⟩

end FastLDMI.Audit.LiveMM
