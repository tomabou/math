import NR53.MenuCost

/-! Callers with a raw completed basis pay for just one initial
inversion. These estimates include this inversion in both regimes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}
variable [DecidableEq F] {W : Input F → ℝ} {s : ℝ} {I : Type*} {Z : I → ℝ}
namespace Charged
variable (z : Charged s W f)
include z

def fixedCost (s : ℝ) (x : Input F) := wideTime (s+1/4) x.rows (spanSize x)

theorem paid_output (x : I → Input F) (b : I → Answer) (L : I → ℕ)
    (v : ∀ i, Valid (x i,b i)) (p : ∀ i, 0 < (x i).rows) :
    Paid F (fun i => ((x i,b i),L i)) (fun i => output f (x i) (b i) (L i))
      (fun i => fixedCost s (x i) + billLoop W f (x i) (b i) (L i)) := by
  let T := fun i => fixedCost s (x i) + billLoop W f (x i) (b i) (L i)
  have u := Paid.input (T := T) (F := F) (a := fun i => ((x i,b i),L i))
  have c := z.power
  have h : Dense F (s+1/4) (fun i => (x i).rows) (fun i => spanSize (x i)) :=
    ⟨z.square,by linarith,p,fun _ => Nat.le_add_right _ _⟩
  have a := u.fst.seq ((paid_coords (fun i => (x i,b i)) h).mono
    (fun i => le_add_of_nonneg_right
      ((zero_le_one.trans (z.one (p i))).trans (z.startBill (p i) _ _))))
  exact ((u.fst.pair a).pair u.snd).seq
    ((z.paid_loop x b L v p).mono (fun _ => le_add_of_nonneg_left
      (by unfold fixedCost wideTime; positivity)))

end Charged
end Route
end NR53.Ordinary
