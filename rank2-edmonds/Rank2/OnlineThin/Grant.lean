import Rank2.OnlineThin.Charge
import Rank2.UniformForest.Sequence
import Rank2.Forest.Label

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineThin
open Online Online.Ordinal
open Forest Forest.Thin Elim Code Run
variable {n k m b d c a N w H : ℕ} {I J T K : Type} {A B : Wire}


universe u
variable {ι : Type u} {V : ι → Wire} {view : T → ι} {p : Flow A V}
    [Field K] [DecidableEq K] {h : K → ℕ} {g : Gauge K} {x : A K}
    {v : UniformForest.Outcome V K} {P : ∀ i, V i K → Prop}

noncomputable def grant (n : ℕ) (p : Flow A V) : Flow A V :=
  Flow.after (reserve n .arg) p

theorem grant_ok (n : ℕ) (hp : Arrives g p x P w H) :
    Arrives g (grant n p) x P (3*n+w) H := by
  have hv : Meets ((reserve n (Code.arg (A:=A))).run (height g) x) x (3*n) 0 := by
    rw [run_reserve]
    exact ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩
  exact (Arrives.after hv hp).weaken le_rfl (by omega)

theorem grant_trace (n : ℕ) (hp : UniformForest.Trace h p x w H v) :
    UniformForest.Trace h (grant n p) x (3*n+w) H v := by
  have ht : UniformForest.Trace h p ((reserve n .arg).run h x).val w H v := by
    rw [run_reserve];exact hp
  have hy := UniformForest.Trace.after (reserve n .arg) ht
  rw [run_reserve] at hy
  simpa only [grant,Code.run,Run.pure,Nat.add_zero,Nat.zero_max] using hy

@[macro_inline] def pay {i : I} (t : Unit → Run I) (ht : (t ()).val = i)
    (hw : (t ()).work ≤ listCost d n) (hz : (t ()).peak = 0) (hn : 1 ≤ n)
    (e : ∀ j, j=i → FF' p view c a) (hc : a+2*d+1 ≤ c) :
    FF' (grant n p) view c 0 where
  run h x :=
    let u := t ()
    let v := (e u.val ht).run h x
    ⟨v.val,u.work+v.work+16,max u.peak v.peak⟩
  ok := by
    intro K _ _ N h x y hx
    cases (e _ ht).ok h hx with
    | fail he hv hh =>
      exact .fail he (by simp only [hz,Nat.zero_max];exact grant_trace n hv)
        (credit hh hw hn hc)
    | send he hv hr hh =>
      exact .send he (by simp only [hz,Nat.zero_max];exact grant_trace n hv)
        (hr.mono (by omega)) (credit hh hw hn hc)
  same := by
    intro K _ _ h g x
    have hs := (e _ ht).same h g x
    exact ⟨hs.1,congrArg (fun w => (t ()).work+w+16) hs.2⟩

end Rank2.OnlineThin

