import Rank2.OnlineLocal.Selector
import Rank2.OnlineLocal.Gather
import Rank2.OnlineLocal.ReachCore
import Rank2.Probe.Violation

/-! Padded rows and columns for a reachability query. Neither
site membership nor a mask lookup is a static branch. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.LensRun
open Online Local Local.Lens
variable {m q d a c : ℕ} {W : Wire} {r : Code W (Flat.Weights m)}

def fee (m q : ℕ) := 2*price q+toll m+256

noncomputable def component (s : Seats m q) (z : Selector m)
    (r : Code W (Flat.Weights m)) (i : Line q) : Code W Scalar :=
  match s.spec.slot i.1 with
  | none => .lit false
  | some j => if z.spec (j,i.2) then .atIdx r (j,i.2) else .lit false

@[macro_inline] def read (s : Seats m q) (z : Selector m)
    (f : EC r c a) (hc : a+64 ≤ c) (i : Line q) :
    EC (component s z r i) c (toll m + price q + 44) := by
  unfold component
  rw [← s.get_val]
  cases he : (s.get i.1).val with
  | none =>
    let u := EC.lit (A:=W) (c:=c) false (by omega)
    exact (EC.charge _ (s.get_cost i.1) u).pad (by omega)
  | some j =>
    dsimp only
    rw [← z.get_val]
    let x := EC.branchI (t:=(z.get (j,i.2)).val = true) (fun _ =>
      f.atIdx (j,i.2) (by omega)) (fun _ => EC.lit false (by omega))
    let y := EC.charge _ (z.get_cost (j,i.2)) x
    exact (EC.charge _ (s.get_cost i.1) y).pad (by omega)

@[macro_inline] def rowAt (s : Seats m q) (z : Selector m)
    (f : EC r c a) (hc : fee m q+a ≤ c) :
    EC (row s.spec z.spec r) c 2 := by
  let h := read s z f (by unfold fee at hc;omega)
  unfold row Code.matrix
  refine EC.tab (a:=4) (fun _ => EC.tab (a:=toll m+price q+44) (fun i => h i) ?_) ?_
  · rw [show Listing.fee (Line q) = 3 from rfl];unfold fee at hc;omega
  · rw [Auto.feeUnit];unfold fee at hc;omega

@[macro_inline] def column (s : Seats m q) (z : Selector m)
    (f : EC r c a) (hc : fee m q+a ≤ c) :
    EC (singleCol s.spec z.spec r) c 4 := by
  let h := read s z f (by unfold fee at hc;omega)
  unfold singleCol Code.matrix
  refine EC.tab (a:=2) (fun i => EC.tab (a:=toll m+price q+44) (fun _ => h i) ?_) ?_
  · rw [Auto.feeFin];unfold fee at hc;omega
  · rw [show Listing.fee (Line q) = 3 from rfl];unfold fee at hc;omega

@[macro_inline] def last {p : Line m → Code W Scalar} (s : Seats m q)
    (f : ∀ i, EC (p i) c a) (hc : fee m q+a ≤ c) :
    EC (lastCol s.spec p) c 4 := by
  unfold lastCol Code.matrix
  refine EC.tab (a:=2) (fun i => EC.tab (a:=a+(price q+20)+1) (fun _ => ?_) ?_) ?_
  · dsimp only
    rw [← s.get_val]
    refine EC.charge _ (s.get_cost i.1) ?_
    split
    · exact (EC.lit false (by unfold fee at hc;omega)).pad (Nat.zero_le _)
    exact f _
  · rw [Auto.feeUnit];unfold fee at hc;omega
  · rw [show Listing.fee (Line q) = 3 from rfl];unfold fee at hc;omega

end Rank2.OnlineLocal.LensRun
