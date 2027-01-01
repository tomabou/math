import FastLDMI.Execution.Control.Setup
import FastLDMI.Execution.Number.Trace

/-! All arithmetic operands in the initial public sizing program are bounded by the extent it actually computes. -/

namespace FastLDMI.Steps.Arithmetic
open Numeric Numeric.Machine Numeric.Dynamic Evaluation
variable {A B C : Type} {m n b a i j t u v D N R L M Q : ℕ}


open Global Reduction.Physical

theorem dimensions_safe (n x y : ℕ) :
    Safe (size (labels n x y)) sizing (n,x,y) := by
  let z := (n,x,y)
  let q := size (labels n x y)
  have h₀ : 64 ≤ q := by unfold q size;omega
  have h₁ : 1 ≤ q := by omega
  have h₂ : 2 ≤ q := by omega
  have h₄ : 4 ≤ q := by omega
  have h₅ : 5 ≤ q := by omega
  have h₅₀ : 50 ≤ q := by omega
  have h₅₂ : 52 ≤ q := by omega
  have L : 52*n+50*(x+1+(y+1))+5 ≤ q := by unfold q size labels;omega
  have a := (Safe.low (x:=z) (h:=by decide) h₅₂).times (Safe.left (z:=z)) h₅₂
    (show n ≤ q by omega) (show 52*n ≤ q by omega)
  have b := ((Safe.right (z:=z)).fst.plus (Safe.low (h:=by decide) h₁)
      (show x+1 ≤ q by omega)).plus
    ((Safe.right (z:=z)).snd.plus (Safe.low (h:=by decide) h₁) (show y+1 ≤ q by omega))
    (show x+1+(y+1) ≤ q by omega)
  have i := (a.plus ((Safe.low (h:=by decide) h₅₀).times b h₅₀
    (show x+1+(y+1) ≤ q by omega) (show 50*(x+1+(y+1)) ≤ q by omega))
    (show 52*n+50*(x+1+(y+1)) ≤ q by omega)).plus (Safe.low (h:=by decide) h₅) L
  have l : labels n x y ≤ q := L
  have t : 2 * labels n x y + 2 ≤ q := by unfold q size;omega
  have w : 4 * labels n x y + 1 ≤ q := by unfold q size;omega
  have r := ((Safe.low (h:=by decide) h₂).times i h₂ l
    (show 2 * labels n x y ≤ q by omega)).plus (Safe.low (h:=by decide) h₂) t
  have s := ((Safe.low (h:=by decide) h₄).times i h₄ l
    (show 4 * labels n x y ≤ q by omega)).plus (Safe.low (h:=by decide) h₁) w
  exact i.pair (r.pair ((Safe.low h₀).times s h₀ w (le_refl q)))

end FastLDMI.Steps.Arithmetic
