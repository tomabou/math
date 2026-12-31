import Rank2.OnlineBatch.Admit

/-! A neighbourhood is accumulated across the colour classes. A visit
to a class starts with a full bucket scan, paying for the recursion. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large Listing
variable {X U T C : Type} {l c : ℕ}
    [Fintype X] [Address X] [Numbered X] [Fintype U] [Address U] [Listing U] [Numbered U]
    [Fintype T] [Address T] [Fintype C] [Address C] [Listing C]

omit [Listing C] [Listing U] [Numbered U] [Address T] in
theorem ask_time (M : Marking X T C) (k : Keys X U l) (x : X) (j : C) :
    Toll (Look.ask k M x j) (Fintype.card U) := by
  unfold Look.ask
  refine Toll.bind (n:=0) ?_ ?_
  · refine Toll.left ?_ _
    unfold Look.probe
    refine Toll.bind (n:=0) (Toll.left (Toll.scanAll _) _) (fun i => ?_)
    refine Toll.weaken (Toll.bind (n:=0) (Toll.left (Toll.scanAll _) _) ?_) (Nat.zero_le _)
    intro j
    refine Toll.right ?_ _
    rcases i with _|a
    · simp only [Keys.lookup];exact Toll.ret _
    rcases j with _|b
    · simp only [Keys.lookup];exact Toll.ret _
    rw [Keys.lookup]
    exact Toll.weaken (Toll.bind
      (Toll.runOn (Toll.readBits _ _) (AtLeast.none _))
      (fun _ => Toll.note _ (AtLeast.none _))) (Nat.zero_le _)
  rintro (_|y)
  · rw [Look.verify]; exact Toll.ret _
  rw [Look.verify]
  exact Toll.weaken (Toll.test (Toll.weaken (Toll.test (Toll.ret _) (Toll.ret _) (AtLeast.none _))
    (Nat.zero_le _)) (Toll.ret _) (AtLeast.none _)) (Nat.zero_le _)

variable [DecidableEq X]

omit [Listing C] [Listing U] [Numbered U] [Address T] in
theorem neighbors_time (M : Marking X T C) (k : Keys X U l) (x : X)
    (q : List C) (hu : 0 < Fintype.card U) :
    Toll (Look.neighbors k M x q) q.length := by
  induction q with
  | nil => rw [Look.neighbors];exact Toll.ret _
  | cons j q ih =>
    rw [Look.neighbors,List.length_cons]
    refine Toll.weaken (Toll.bind (n:=q.length) (ask_time M k x j) ?_) (by omega)
    intro i
    refine Toll.bind (n:=0) (f:=Look.admit i) ih (fun s => ?_)
    rcases i with _|i
    · rw [Look.admit];exact Toll.ret _
    rw [Look.admit]
    exact Toll.weaken (Toll.test (Toll.ret _) (Toll.note _ (AtLeast.none _))
      (AtLeast.none _)) (Nat.zero_le _)

namespace Signs
@[noinline, nospecialize] def neighbors (M : Signs X T C) (k : Keys X U l) (x : X)
    (q : List C) (hu : 0 < Fintype.card U)
    (hc : 3*limit (Fintype.card X)+fee C+3*fee U+100 ≤ c := by decide) :
    EF (Look.neighbors k M.logical x q) c 1 :=
  descendList (P:=fun r => EF (Look.neighbors k M.logical x r) c 1)
    (fun _ => by rw [Look.neighbors];exact EF.ret _)
    (fun j _ next => by
      rw [Look.neighbors]
      let d := c-(2*fee U+68)
      exact EF'.mount (M.ask (c:=d) k x j (by unfold d;omega)) (fun i =>
        EF'.bind (view:=id) (next ()) (fun s => admit i s (by omega)))
        (AtLeast.weaken (Toll.finish (ask_time M.logical k x j)) hu)
        (by unfold d;omega) (by unfold d;omega)) q

@[macro_inline] def one (M : Signs X T C) (k : Keys X U l) (x : X)
    (hu : 0 < Fintype.card U)
    (hc : 3*limit (Fintype.card X)+2*fee C+3*fee U+100 ≤ c := by decide) :
    EF (Look.one k M.logical x) c 0 := by
  unfold Look.one
  refine EF'.test (EC.atIdx EC.snd x (by omega)) (fun _ => ?_)
    (b:=1+fee C+1) (fun _ => EF.ret _) (by omega)
  refine EF'.mono (c:=c-fee C+fee C) ?_ (by omega) le_rfl
  refine EF'.enumerate (I:=C) ?_ ?_
  · intro l hl
    rw [← hl]
    exact M.neighbors k x l hu (by omega)
  rw [← Finset.card_univ,← length_ordered]
  exact neighbors_time _ _ _ _ hu

variable [Listing X] [DecidableEq U]
@[noinline, nospecialize] def listings (M : Signs X T C) (k : Keys X U l) (S : Finset X)
    (hu : 0 < Fintype.card U)
    (hc : 3*limit (Fintype.card X)+2*fee X+2*fee C+3*fee U+104 ≤ c := by decide) :
    EF' (Look.listings k M.logical S) (Slots.view id) c (4*fee X+2*fee U+24) := by
  let t := EF.everyConst (c:=c) (a:=0) (p:=Look.one k M.logical) ∅
    (fun x => M.one k x hu (by omega)) (by omega)
  exact (t.runOn ((EC.arg.pair (directory k (by omega))).pair
    (EC.buildSet S (by omega)))).mono le_rfl (by omega)

end Signs
end Rank2.Online.Batch
