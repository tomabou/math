import FastLDMI.Blocking.Pipe.Series.Labor

/-! The public number of restarts contributes a single logarithmic factor. -/

namespace FastLDMI.Blocking.Tree
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open Finset LDMI Micro Arms.Dag
open MM (Result Bound tabulate)
open Control Numeric Numeric.Power
noncomputable section

variable {V W D K : Type} [Field K] [DecidableEq K]
    {N m n k b c t h j i r q z ℓ C G L M a : ℕ} {x : Curve.Schedule} {d : Curve.Sizes}
    {θ : MM.Kernels} {u v : Fin N} {S P T R U H : Finset (Fin N)} {φ ψ : Fin N → Fin N}

namespace Fuel
variable {p requests roots ticks names extra depth limit gas W num runs : ℕ}

theorem search_mono (h : num ≤ n) : searches num ≤ searches n := by
  unfold searches
  exact Nat.add_le_add_right (Nat.clog_mono_right _ (Nat.add_le_add_right h 2)) 1

theorem search_pos (n : ℕ) : 0 < searches n := Nat.succ_pos _

theorem forward (h : Curve.Balanced d) (b : gas ≤ 25000*units d roots requests)
    (e : num ≤ d.capacity) :
    forwardWork (maxWidth d) d.capacity num d.levels d.trail gas ≤
      searches d.capacity * (32000000000000 * labor d roots requests) := by
  obtain ⟨p,w,_,u,t⟩ := labor_facts (roots:=roots) (requests:=requests) h
  have z := Nat.mul_le_mul (search_mono e) (test_cost h b e)
  have i := Nat.le_mul_of_pos_left (labor d roots requests) (search_pos d.capacity)
  have g : indexBudgetTime ≤ 100 := by decide
  have a : searchSetup ≤ 100 := by decide
  have k : searchDone ≤ 100 := by decide
  unfold forwardWork decisionBound
  rw [Nat.mul_left_comm (searches d.capacity)] at z ⊢
  omega

theorem playback (h : Curve.Balanced d) (b : ticks ≤ 25000*units d roots requests)
    (e : num ≤ d.capacity) :
    playbackWork (maxWidth d) num d.levels ticks ≤
      2000000000000*labor d roots requests := by
  obtain ⟨p,w,_,u,t⟩ := labor_facts (roots:=roots) (requests:=requests) h
  obtain ⟨_,_,_,v⟩ := limits (roots:=roots) (requests:=requests) h
  have y := width_bound h
  have s := h.top
  have g : offload ≤ 100 := by decide
  have a : prepareStage ≤ 100 := by decide
  have m := Nat.mul_le_mul b y
  have n := Nat.mul_le_mul v y
  have k := Nat.mul_le_mul_left (7*d.levels+3) a
  unfold playbackWork replayAllowance
  have r : units d roots requests*width d = labor d roots requests := mul_comm ..
  ring_nf at m n k r ⊢
  omega

theorem boot (h : Curve.Balanced d) :
    (d.levels+1)*(800*memoryWidth d.capacity (store d.capacity)) + 60 ≤
      600000*labor d roots requests := by
  have z := (labor_facts (roots:=roots) (requests:=requests) h).2.2.2.2
  have a := (limits (roots:=roots) (requests:=requests) h).2.2.2
  have p := h.top
  have b := width_bound h
  unfold maxWidth at b
  have y := Nat.mul_le_mul (show d.levels+1 ≤ 2*units d roots requests by omega)
    (show memoryWidth d.capacity (store d.capacity) ≤ 300*width d by omega)
  unfold labor at z ⊢
  ring_nf at z y ⊢
  omega

end Fuel

end
end FastLDMI.Blocking.Tree
