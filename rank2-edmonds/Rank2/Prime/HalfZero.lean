import Rank2.Prime.FluxLaw
import Rank2.Prime.Consistent

/-! The inactive side requires no path or tree representation for sufficiency. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

theorem dual_exists (W : Cells m K) :
    ∃ w, Bilinear.Dual (Lift W) (Symbol m K) w := by
  let Z : Mid m K := Matrix.of fun i j => if j.2 = 0 then R W j.1 i.1 else 0
  let f := liftHom m K
  let T := res (Z.map f) (scales (Symbol m K))
  let u : Right m (FunctionField m K) := Matrix.of fun _ _ => 1
  refine ⟨fun i => (T*u) (i,0) (),fun i => ?_⟩
  have hr : Resolves (Z.map f) (scales (Symbol m K)) T :=
    of_regular (disp_regular Z (Support.all m) 0)
  have he := congrArg (fun r => r 0 ()) (solve_block hr u i)
  simpa [Z,u,Pulse.lift,Matrix.mul_apply,Matrix.sum_apply,Fin.sum_univ_two,R] using! he

def Blank (W : Cells m K) := ∀ i j, Q W i j = 0

theorem lower_sound (hw : Standard W) (hs : Half W) (hc : Clear W) (hf : First W)
    (hq : Blank W) : Sound W := by
  have hu := Pulse.lift_positive (liftHom m K) W
  have hb : Blank (Lift W) := by
    intro i j
    exact (map_eq_zero (liftHom m K)).mpr (hq i j)
  have hc' : Clear (Lift W) := by
    intro i j hj hn
    rw [Lift,hu] at hj
    exact (map_eq_zero (liftHom m K)).mpr (hc hj hn)
  have hf' : First (Lift W) := by
    intro i j k hn
    rw [Lift,Pulse.lift_far] at hn
    have he := congrArg (liftHom m K) (hf (k := k) hn)
    simpa only [first,map_mul,map_add,map_sub,map_zero] using! he
  apply sound_of_fits
  intro v y h
  obtain ⟨w,d⟩ := dual_exists W
  refine Bilinear.cancel (Pulse.lift_standard _ hw) ((Pulse.lift_half _ _).mpr hs)
    hc' hf' (fun i => Symbol.ne i (P W i i)) ?_ d h.snd
  intro i
  simpa only [show ∀ j, Q (Lift W) i j = 0 from hb i,zero_mul,add_zero] using h.fst i

end Rank2.Prime
