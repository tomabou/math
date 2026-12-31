import Rank2.OnlineLocal.TestLoop

/-! Uniform tester for a compact column set. The public builder has
a specified cheap default on oversized tables. This keeps the control
interface total even before a compression invariant is known. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Border
open Online Reach
variable {m d a b c : ℕ} {J : Type} [Fintype J] [Address J] {e : Tools d m}

noncomputable def tested (e : Tools d m) (J : Type) [Fintype J] [Address J] : Build d m J :=
  if Fintype.card J ≤ m*2 then Reach.collect e J else Reach.blank d m J

theorem tested_eq (e : Tools d m) (h : Fintype.card J ≤ m*2) :
    tested e J = Reach.collect e J := ite_eq_left h

@[macro_inline] def runCollect (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (hj : Fintype.card J ≤ m*2) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c) :
    EC (Reach.collect e J) (c+b+512) 9 := by
  let z := (Numbered.code (I:=Line m)).symm
  refine (spanLoop z (P:=fun l => EC (Reach.fill e J l) (c+b+512) 9)
    (fun _ => (blankAt d m J).mono (by omega) le_rfl)
    (fun i l ih => ?_) _ le_rfl).relabel (by rw [suffix_all,InOrder.listed];rfl)
  rw [Reach.fill]
  exact (ih ()).next (nextAt (e:=e) v s i hj he (by omega)) (next_paid _ _ _) (by omega)

@[macro_inline] def runTest (v : EC (resolve e.search e.piv e.align) c a)
    (s : EC e.solve c b) (J : Type) [Fintype J] [Address J] [Listing J]
    (z : ℕ) (hz : z=Fintype.card J) (he : Listing.fee J ≤ 1) (hc : a+b+1024 ≤ c) :
    EC (tested e J) (c+b+512) 32 := by
  by_cases hj : z ≤ m*2
  · have ht : Fintype.card J ≤ m*2 := hz ▸ hj
    rw [tested_eq _ ht]
    exact (runCollect (e:=e) v s J ht he hc).control.pad
  · have ht : ¬ Fintype.card J ≤ m*2 := hz ▸ hj
    rw [tested,ite_eq_right ht]
    exact (blankAt d m J).control.mono (by omega) (by decide)

end Rank2.OnlineLocal.Border
