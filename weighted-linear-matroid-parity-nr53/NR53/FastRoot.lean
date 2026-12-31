import NR53.FastMaximum
import NR53.RootAnswer

/-! Batched ordinary optimization on the P.9 root array, starting at the designated completed basis. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Rack
open Finset Matrix Ordinary Skew Fan
variable {F I : Type} [Field F]

namespace Loom
variable {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)} {B : Matrix I I F}
  {m : Format I (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}
variable [Fintype I] [DecidableEq I]

variable [DecidableEq F]

def rapid (x : Loom F) := Route.peak (program x.tray)

theorem paid_rapid {X : Type*} {δ : ℝ} (h : 0 < δ) (x : X → Loom F) (p : ∀ i, 0 < (x i).r) :
    Paid F x (fun i => (x i).rapid)
      (fun i => Route.timeAt (5/3+δ) (program (x i).tray).1) := by
  have g := Route.paid_peak_fast h (fun i => program (x i).tray)
    (fun i => valid _ (x i).sized) p
  refine (paid_array x (fun i => Route.time_low (x:=(program (x i).tray).1) h (p i)) ?_).seq g
  intro i
  let y := (program (x i).tray).1
  have b := Route.product_cover (x:=y) (5/3+δ) (by linarith) (p i)
  have u : 0 < y.rows := p i
  have l : (y.rows:ℝ) ≤ y.rows*(spanSize y:ℝ) :=
    le_mul_of_one_le_right (by positivity)
      (by exact_mod_cast u.trans_le (Nat.le_add_right _ _))
  have v : (↑(2*y.pairs):ℝ) ≤ y.rows*(spanSize y:ℝ) :=
    (Nat.cast_le.mpr (Nat.le_add_left _ _)).trans
      (le_mul_of_one_le_left (by positivity) (by exact_mod_cast u))
  exact ⟨l.trans b,v.trans b,(mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.le_add_left (2*y.pairs) y.rows)) (Nat.cast_nonneg y.rows)).trans b⟩

end Loom
end NR53.Rack
