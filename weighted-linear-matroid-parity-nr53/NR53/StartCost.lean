import NR53.SeatCost

/-! Computing the first signed dictionary together with its basis
costs no more asymptotically than the implemented ordinary call. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Legs
open Ordinary Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}

def opening (x : Data F) := (initialPeak x,dictionary x)

def startBill (δ : ℝ) (x : Data F) := Route.timeAt (5/3+δ) x.1

theorem paid_opening {δ : ℝ} (e : 0 < δ) (x : I → Data F) (b : ∀ i, 0 < (x i).1.rows)
    (v : ∀ i, Valid (solved (x i))) :
    Paid F x (fun i => opening (x i)) (fun i => startBill δ (x i)) := by
  let T := fun i => startBill δ (x i)
  let s := fun i => solved (x i)
  have d : Dense F (9/4+δ) (fun i => (s i).1.rows) (fun i => spanSize (s i).1) :=
    ⟨square_product F δ e,by linarith,b,fun _ => Nat.le_add_right _ _⟩
  have f (i) : wideTime (9/4+δ) (s i).1.rows (spanSize (s i).1) ≤ T i := by
    change (↑(x i).1.rows:ℝ)^(9/4+δ-1) * spanSize (x i).1 ≤
      (↑(x i).1.rows:ℝ)^(5/3+δ) * spanSize (x i).1 * (logFactor (spanSize (x i).1):ℝ)^2
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by exact_mod_cast logFactor_pos _)))
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast b i) (by linarith)) (by positivity)
  have q : Paid F x (fun i => beginTable (x i)) T := by
    apply (paid_entry x).grow 2
    intro i
    have g := Route.raw_cover e (b i)
    unfold time; push_cast at g ⊢; exact g
  have m := paid_initial e x b
  have p := Paid.input (a := x) (T := T) (F := F)
  have a : Paid F x s T := (p.fst.fst.pair (q.fst.pair p.fst.snd.snd)).pair m
  have h := (a.pair q.snd).seq ((paid_post (s := s)
    (u := fun i => (beginTable (x i)).2.1) (v := fun i => (beginTable (x i)).2.2)
    d v).mono (U := T) f)
  exact m.pair h

end NR53.Legs
