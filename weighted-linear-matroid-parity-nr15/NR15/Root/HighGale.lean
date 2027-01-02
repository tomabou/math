import NR15.Flag.Arrival
import NR53.WideLabWindow

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Gale
open NR53.Branched NR53.Front NR53.Phys NR53.Phys.Uncut NR15.Flag.Motion
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ} {e : ℕ}
  {X : I → NR15.Flag.Motion.Task F} {V : I → RankedGrid F} {D : I → Archive.Wide.Seed F}
  {T : I → ℝ} {B : I → ℕ} {J : Issuer F}
local notation "R" => fun i => (request (X i) 1 (V i),D i)
local notation "L" => fun i => logFactor (B i)

variable (b : Budget T) (u : ∀ i, Launch (X i) 1 (V i))
  (a : ∀ i, area (X i) ≤ T i)
  (w : ∀ i, ((axes (X i):ℝ)+1)*((height (X i):ℝ)+1) ≤ T i)

include b a in
theorem paid_send :
    Paid F (fun i => request (X i) 1 (V i)) (fun i => send (X i) 1 (V i)) T := by
  have q := Paid.input (F:=F) (a:=fun i => request (X i) 1 (V i)) (T:=T)
  have h := q.fst.seq (paid_clock b a)
  have v := Fixed.var (F:=F) (X:=((ℕ × Plan) × Digit.Bare F) × ℕ × RankedGrid F)
  have m := v.fst.snd.fst.snd.snd.fst.fst.fst.fst.fst
  have r := v.fst.fst.fst
  have s := v.snd.fst
  have y := (((Fixed.num 20).times (m.snd.inc (.num 1))).inc r).inc (s.times s)
  have z := (((Fixed.num 20).times (m.fst.inc (.num 1))).inc r).inc (s.times s)
  exact ((y.pair z).pair (m.fst.pair s)).paid _ b |>.pair (h.pair q.snd.snd)

variable (engine : Timeline.Track.Wide.Service J δ (Timeline.Track.Wide.price δ e) logFactor)
    (d : 0 < δ) (v : ∀ i, Timeline.Track.Wide.Supported
      (axes (X i)) (clock (X i)) (D i) (top (X i) 1) (B i))
    (k : ∀ i, span (X i) 1 ≤ B i)
    (g : ∀ i, Timeline.Track.Wide.price δ e (top (X i) 1) (B i) ≤ T i)
include b a w u engine d v k g

theorem paid_result :
    ∃ W : I → Grid F, (∀ i, Window.Stored (endAt (X i)) (W i)) ∧
      Paced F R (fun i => output (X i) (W i)) T L := by
  obtain ⟨Y,h,j⟩ := engine.commit d (fun i => (u i).started)
    (fun i => (u i).padded) v k
  have e (i) : (Y i).1 = thin (conclude (clock (X i))) ∧
      (∀ a, Window.Stored (close (conclude (clock (X i))) a) (Y i).2) ∧
        litData (Window.expose (Y i)) = litData (conclude (clock (X i))).1.1 := by
    obtain ⟨_,_,z⟩ := j i
    exact ⟨z.metadata,fun l => (Window.reused z l).1,(Window.reused z (fun _ => 0)).2⟩
  refine ⟨fun i => (Y i).2,fun i => (e i).2.1 _,?_⟩
  have q := Paced.input (F:=F) (a:=R) (T:=T) (Q:=L)
  have c := q.fst.fst
  have m := ((q.fst.thenPaid (paid_send b a)).pair q.snd).seq (h.mono g)
  have t (i) : (axes (X i):ℝ) ≤ T i := by
    refine (le_add_of_nonneg_right zero_le_one).trans ?_
    exact (le_mul_of_one_le_right (by positivity) (by simp)).trans (w i)
  have z₀ (i) : aspect (Y i).1.1.1.1.1 ≤ T i := by
    rw [(e i).1]
    change ((↑(endAt (X i)).1.1.1.1.1:ℝ)+1)*((↑(endAt (X i)).1.1.1.1.2:ℝ)+1) ≤ _
    rw [(u i).shape]; exact w i
  have z := m.thenPaid ((Window.paid_screen Y).mono z₀)
  have l := m.fst
  rw [show (fun i => (Y i).1) = fun i => thin (conclude (clock (X i))) from
    funext (fun i => (e i).1)] at l
  have y := (l.pair c.snd.fst.snd.snd.fst.fst.snd).thenPaid
    (paid_stop (X:=X) b (fun i => by rw [(u i).shape]; exact t i))
  rw [show (fun i => litData (Window.expose (Y i))) = fun i => tip (X i) from
    funext (fun i => (e i).2.2)] at z
  exact (c.pair (y.pair (z.pair m.snd))).thenPaid (paid_arrive b u t)

end Gale
end NR15.Root.High
