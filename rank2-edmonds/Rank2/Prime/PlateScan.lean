import Rank2.Prime.Plate

/-! All predicates for a tree rectangle use a bounded number of arithmetic operations and reads. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

open Rank2.Internal.Cut (AddrV SelectV Track Mask PrimeReply)
open Rank2.Internal.Star (TableW)
open Frag
variable {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {m d h w n l N L : ℕ}
    {A B D : Wire} {x : A K} {y : B K} {W Z : Cells m K}
    {z : Fin d → K} {s : Support m} {o i j k : Fin m}
variable {T : Tariff m} {U V : Prop} {p q : Code A (PrimeReply m)} {r : PrimeReply m K}
variable {E : Supply d m} {need : Bool}
open Atomic
namespace Scan
open Numeric
variable {a b t : K} {u v : Fin m}
variable {p q τ σ : Fin m → Fin m}

theorem item_budget {i j k l : SelectV (Rooted d m) m}
    (hi : cap i ≤ 5) (hj : cap j ≤ 5) (hk : cap k ≤ 5) (hl : cap l ≤ 5) :
    cap (errorF d m i j k l) ≤ 65536 := by
  simp only [errorF,rowT,row,nonT,non,edge,far,ne,Bridge.Scene.same,Atomic.fail,lockedF,
    both,either,opposite,getGap,thirdF,fourthF,sigmaF,Code.divide,Atomic.triF,Atomic.quadF,Atomic.linearF,Atomic.detF,Atomic.pathF,Atomic.sumF,Atomic.prodF,getH,getP,getQ,getR,box,Code.get,Code.atIdx,Code.add,Code.mul,Code.sub,cap]
  omega

theorem issue_ok (hr : Ready g h z W) (hw : Standard W) (p q σ τ : Fin m → Fin m)
    (a : Index m) :
    Tests g (testIssue d a) (((z,W),p,q),σ,τ) (issue W p τ a) 65536 (roof 65536 h) := by
  apply Atomic.test (low_tree hr p q σ τ)
  · exact item_budget (vertex_cap ..) (vertex_cap ..) (vertex_cap ..) (vertex_cap ..)
  have he : Standard (val (rowT d m) (((z,W),p,q),σ,τ)) := hw
  unfold testIssue errorF
  rw [val_both,edge_iff,val_either,val_both,edge_iff,val_either,val_both,edge_iff,fail_tri,
    val_both,far_iff,val_opposite,val_isZero,thirdF_eq,val_both,val_isZero,getH_eq,
    val_both,val_isZero,getH_eq,val_both,edge_iff,val_both,lockedF_ok he,val_opposite,
    val_isZero,fourthF_eq,val_read]
  rw [decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,vertex_eq,vertex_eq,vertex_eq,vertex_eq]
  rfl

def applyIssue (need : Bool) (E : Supply d m) (a : Index m) : TestTree d m :=
  let t := a.2.2
  address (vertex d a t.1) (fun i =>
    address (vertex d a t.2.1) (fun j =>
      address (vertex d a t.2.2.1) (fun k =>
        address (vertex d a t.2.2.2) (fun l => .seq .fst (action need E i j k l)) E.o)
        E.o) E.o) E.o

theorem issue_act (ha : Available E T need) (hr : Ready g h z W) (hw : Picture W)
    (hp : Anchors W p q) {a : Index m} (he : issue W p τ a) :
    Executes T g h 113 (applyIssue need E a) (((z,W),p,q),σ,τ) (Check W (slots need) U) := by
  have hl := low_tree hr p q σ τ
  have hv (t : Fin 4) := vertex_eq z W p q σ τ a t
  have hk (t : Fin 4) : cap (vertex d a t) ≤ 256 := (vertex_cap ..).trans (by decide)
  unfold applyIssue
  dsimp only
  apply dispatched (n := 112) hl (hv a.2.2.1) (hk _) E.o
  apply dispatched (n := 111) hl (hv a.2.2.2.1) (hk _) E.o
  apply dispatched (n := 110) hl (hv a.2.2.2.2.1) (hk _) E.o
  apply dispatched (n := 109) hl (hv a.2.2.2.2.2) (hk _) E.o
  exact Executes.via (Cost.fst (refs_low hr p q) _) (action_ok ha hr hw hp he)

end Scan

end Rank2.Prime
