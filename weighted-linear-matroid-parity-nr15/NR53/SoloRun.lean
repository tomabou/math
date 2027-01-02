import NR53.SoloService
import NR53.SoloBill
import NR53.RouteInput

/-! Single augmentation at a time with the cost controlled by the
number of successes, and a capped total width. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Elim
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p} {B J K R : Selection p}
  {S T U : Selection r} {q t d m L P : ℕ}
namespace Route
variable {x : Input F} {b u v : Answer} {f : Service F} {y : Fragment}
variable [DecidableEq F] {δ : ℝ} {I : Type*} {Z : I → ℝ}

def follow (x : Input F) (b : Answer) (L : ℕ) :=
  output (unitService (HI.first F)) x b L

theorem follow_exit (v : Valid (x,b)) (p : 0 < x.rows) (L : ℕ) :
    Exit x b L (follow x b L) := finishes v p _ L

def singleTime (s : ℝ) (x : Input F) (b : Answer) (L : ℕ) :=
  singleBill x b L (follow x b L) * oneRate s x

theorem paid_follow (hδ : 0 < δ) (x : I → Input F) (b : I → Answer) (L : I → ℕ)
    (v : ∀ i, Valid (x i,b i)) (p : ∀ i, 0 < (x i).rows) :
    Paid F (fun i => (entry (x i,b i),L i)) (fun i => follow (x i) (b i) (L i))
      (fun i => singleTime (2+δ) (x i) (b i) (L i)) := by
  have a := unit_charged F hδ
  exact (a.paid_loop x b L v p).mono (fun i => a.one_bill rfl (v i) (p i) (L i))

end Route
end NR53.Ordinary
