import Rank2.UniformForest.Decode
import Rank2.UniformForest.Observe

/-! A trace of the original sparse route for arbitrary continuation
and height monitor. The work lower bound will pay for decoding the
small output and the two ordered ranges. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Rank2.UniformForest.Scan
open Forest.Bfs Forest.Bfs.Device Online
variable {A : Wire} {m d j : ℕ}
open Run
variable {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}
    {I : Type} {F : Forest.Atlas m I} {P : Forest.Plan F} {hp : P.Legal}
    {f : Frames m} {x : Vector (Cell m) m}

abbrev run (z : Forest.Bfs.Sheet m) (h : K → ℕ) :=
  (Device.solve (A:=UnitW) z).run h ()

theorem independent (z : Forest.Bfs.Sheet m) (h : K → ℕ) (a : A K) :
    (Device.solve z).run h a = run z h := by
  have he : (Device.load z).run h a = (Device.load (A:=UnitW) z).run h () := by
    simp only [Device.load,pack,Code.run,Run.bind,Run.step,Run.pure]
  simp only [run,Device.solve,Code.run,he]

theorem lower (z : Forest.Bfs.Sheet m) (h : K → ℕ) :
    m ≤ (run z h).work := by
  have he : m ≤ ((Device.load (A:=UnitW) z).run h ()).work := by
    simp only [Device.load,Code.run,Run.tab]
    calc
      m = ∑ _ : Fin m, (1 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum (fun i _ => by omega)
  rw [run,Device.solve,Code.run,Run.bind_work]
  exact he.trans (Nat.le_add_right ..)

theorem answers (z : Forest.Bfs.Sheet m) (h : K → ℕ) :
    (run z h).val = readings (inspect z) (gather z (inspect z)) :=
  ((Device.solve (A:=UnitW) z).run_same h (height none) ()).1.trans
    (solve_ok (A:=UnitW) (K:=K) none z ()).1

def Valid (hp : P.Legal) := {f : Frames m // Read (sheet hp) f}

noncomputable def unpacked (hp : P.Legal) (z : Valid hp) : Snapshot hp :=
  z.property.exact

theorem observed (h : K → ℕ) (a : A K) (hf : Read (sheet hp) f) :
    ∃ w, (run (sheet hp) h).work ≤ w ∧
      Trace h (Device.route hp) a w (run (sheet hp) h).peak
        (.send hf.exact a) := by
  let z := sheet hp
  let t := (Device.solve z).run h a
  have ht : t = run z h := independent z h a
  have ho : Neutral h (Device.observe m) (a,t.val) f.payload := by
    rw [ht,answers,hf.payload]
    exact observeRead _ _ (Device.output_depth (symmetric z))
  obtain ⟨b,hb⟩ := ho
  let v := (a,t.val)
  have hs : Trace h (Forest.Flow.send f.payload (V:=fun _ => A) Code.fst) v
      0 0 (.send f.payload a) :=
    Trace.send (V:=fun _ => A) h v f.payload Code.fst
  have hh := hb.bind (q:=fun d => Forest.Flow.send d (V:=fun _ => A) Code.fst) hs
  have hr : Trace h (Device.readout z) a (t.work+b) t.peak
      (.send f.payload a) := by
    have hx := Trace.after (a:=a) (Code.pair Code.arg (Device.solve z)) hh
    unfold Device.readout Forest.Flow.keep
    simpa only [Code.run,Run.bind,Run.pure,t,zero_add,add_zero,Nat.zero_max,Nat.max_zero]
      using hx
  rw [ht] at hr
  refine ⟨(run z h).work+b+0,by unfold z;omega,?_⟩
  rw [← Nat.max_zero (run (sheet hp) h).peak]
  unfold Device.route
  refine hr.bind ?_
  rw [dite_eq_left (congrFun hf.payload)]
  exact Trace.label h a hf.exact

end Rank2.UniformForest.Scan
