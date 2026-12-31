import Rank2.Resize.Run

/-! Rank and canonical support after both reductions. -/
set_option autoImplicit false
namespace Rank2.Resize
open UniformMM Run Pencil Polynomial RightBasis
open UniformPre (Reduced)
open Synth (Answers)
variable {n p m b C w : ℕ} {K : Type} [Field K] [DecidableEq K]
    {B : Config} {D E s : ℝ} {full : Bool}

theorem Valid.sound (hv : Valid B C D E s) (g : Gauge K) (a : Data n p m K) (f : Kernel K)
    (hf : ∀ x, Answers full x (f (size n p m) x) w) :
    Answers full a (run B (height g) a f) (w+fee D E s n p m) := by
  obtain ⟨b,ha⟩ := bounded g a
  let q : Runner n p K := fun d x => UniformPre.finish B (height g) x (f d)
  let W := ⌊E*(extent n p (size n p m):ℝ)^s⌋₊ + w + 20
  have hh (x : Data n p (size n p m) K) : Answers full x (q _ x) W := by
    obtain ⟨b',hx⟩ := bounded g x
    exact UniformPre.finish_answer (f:=f _) hv.pre hx (fun y _ => hf y)
  have h := RightBasis.run_ok hv.square hv.pivots hv.pos hv.two.le ha q hh
  exact lift_cost h (by unfold W fee;omega)

end Rank2.Resize

