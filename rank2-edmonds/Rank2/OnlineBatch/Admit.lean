import Rank2.OnlineBatch.Candidate

/-! The neighbourhood is a finite list without repetitions. A fresh
insertion is paid by the very scan that tests for a prior occurrence. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {X : Type} [Fintype X] [Address X] [Numbered X] [DecidableEq X] {A : Wire} {c : ℕ}

@[macro_inline] def same (i j : X) (hc : 4 ≤ c := by decide) :
    EC (Look.same (A:=A) i j) c 0 := by emit_ec

@[macro_inline] def duplicate (i : X) (s : Finset X) (hc : 8 ≤ c := by decide) :
    EC (anyAllL (Look.same (A:=A) i) (ordered s)) c 3 := by
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.subset s ?_ ?_
  · intro l hl
    rw [← hl]
    exact EC.anyAllL (fun j => same i j (by omega)) l (by omega)
  rw [← length_ordered]
  exact AtLeast.anyAllL _ _

@[noinline, nospecialize] def admit (i : Option X) (s : Finset X)
    (hc : 9 ≤ c := by decide) : EF (Look.admit (A:=A) i s) c 2 := by
  rcases i with _|i
  · rw [Look.admit]; exact (EF.ret _).mono le_rfl (by omega)
  rw [Look.admit]
  refine EF'.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EF'.prepareEq (view:=id) (fun _ => addFresh i s)
    (addFresh_eq i s) (addFresh_work i s) rfl ?_ ?_
  · intro D e
    rw [← e]
    exact EF'.test (duplicate i s (by omega)) (fun _ => EF.ret _)
      (fun _ => EF.note (EC.addr i (by omega)) D) (by omega)
  exact Toll.weaken (Toll.test (Toll.ret _) (Toll.note _ (AtLeast.none _))
    (AtLeast.anyAllL _ _)) (by rw [length_ordered];omega)

end Rank2.Online.Batch
