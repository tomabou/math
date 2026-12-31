import Rank2.OnlinePhase.Interface

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlinePhase
open Online Online.Ordinal
open Forest Forest.Epoch Forest.Epoch.Loop UniformForest OnlineAssets OnlineSchedule
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}

variable {s p t v l u r : ℕ} {f : Rates} {j : Design m n p} {U : Assets f d m p}


open OnlineSecant (allocation allot)
open Forest.Secant (allocate allocated)
open OnlineLocal.StationRun

variable {q : ℕ} {j₀ : Design m 0 p}

@[macro_inline] def pay {u : Code A B} (t : EC u c a) (hu : a ≤ c * (w+1)) :
    EC (.seq (allocate w) u) c 0 where
  run := t.run
  ok := by
    intro K _ _ N h x y hx
    have hs := t.ok h hx
    rw [Code.run,allocated]
    refine ⟨hs.rep.mono ?_,?_,allocation hs.paid le_rfl hu⟩
    · simp only [Run.bind];omega
    simp only [Run.bind,Nat.zero_max,hs.peak]
  same := t.same

@[macro_inline] def reservePhase (e : Begin U j (q*span m) (q*reserve m)) :
    EC (phase U j) (allowance q m) 0 :=
  pay (w:=reserve m) (numerical (U:=U) (j:=j) (fun i => (e i).mono (room q m).1 le_rfl)
    (room q m).2.1) (room q m).2.2

@[macro_inline] def reserveStep (e : Begin U j₀ (q*span m) (q*reserve m)) :
    Works (step U j₀) (allowance q m) 0 := by
  intro i
  have hu := (room q m).2.2
  exact OnlineSecant.allot (m:=reserve m) (still (U:=U) (j₀:=j₀)
    (fun j => (e j).mono (room q m).1 le_rfl) (room q m).2.1 i) le_rfl
    (by omega)

end Rank2.OnlinePhase

