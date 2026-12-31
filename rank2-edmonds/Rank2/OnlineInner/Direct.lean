import Rank2.OnlineInner.Residual

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineInner
open Online Internal Internal.Cut Internal.Cut.Docket
variable {m d k L c a b : ℕ} {A B : Wire}


def launchPrime (S : OnlineWeight.Scheme) (need : Bool) (hm : 5 ≤ m) (hd : 6 ≤ d)
    (r : Guard (RawSolver d m)) (e : EC r.spec c a) :
    EC (largeCase S need hm hd r.spec) (c+a+2097152) 64 := by
  have hs : permit ≤ c+a+2097152 := by unfold permit;omega
  have ht : sweepCap ≤ c+a+2097152 := by unfold sweepCap;omega
  let o : Fin m := ⟨0,by omega⟩
  exact (((openEC d m).mono hs le_rfl).seq
    (((outerCheck d m).mono hs le_rfl).cond
      (fun _ => (outerScan hd o).mono hs le_rfl)
      (fun _ => ((primeCheck d hm).mono ht le_rfl).cond
        (fun _ => (primeEC S need hd o).mono hs le_rfl)
        (fun _ => EC.fst.seq (e.mono (by omega) le_rfl)) (by omega)) (by omega))).up (by decide)

def directRun (S : OnlineWeight.Scheme) (need : Bool) (f : Guard Secondary)
    (e : SecondaryRun f.spec c a) : DirectRun (direct S need f.spec) (c+a+2097152) 80 := by
  intro d m
  have hs : permit ≤ c+a+2097152 := by unfold permit;omega
  unfold direct
  exact (EC.branchD (fun hd => EC.branchD
    (fun hm => (launchPrime S need hm hd (Guard.wrap (f.spec d m hm hd))
      ((e d m hm hd).adjust (Guard.spec_wrap _).symm)).adjust (by rw [Guard.spec_wrap]))
    (fun _ => EC.branchD
       (fun hn => (tinyEC hd ⟨0,hn⟩).mono hs le_rfl)
       (fun _ => (emptyEC m).mono hs le_rfl)))
    (fun _ => (emptyEC m).mono hs le_rfl)).up (by decide)

def cellCode (i j : Fin m) : EC (rawCell i j) permit 32 := by
  emit_ec [@normalEC]

def normalize (d m : ℕ) : EC (prepareRaw d m) permit 8 := by emit_ec [@cellCode]

theorem normalize_floor (d m : ℕ) : AtLeast (prepareRaw d m) m := by
  unfold prepareRaw
  refine AtLeast.weaken (AtLeast.pair (AtLeast.none _)
    (AtLeast.seq (AtLeast.none _) (AtLeast.tab _))) ?_
  simp

end Rank2.OnlineInner
