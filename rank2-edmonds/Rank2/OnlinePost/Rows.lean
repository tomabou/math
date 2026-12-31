import Rank2.OnlinePost.Arrange
import Rank2.OnlineFeed.Filled

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Rank2.OnlinePost
open Forest Forest.Epoch Forest.Circuit Online OnlineAssets OnlineSchedule
open UniformForest UniformForest.Interior
open scoped Classical

variable {n p m b k c t a d N l u w : ℕ} {A B : Wire}
    {f : Rates} {j : Design m n p} {X : Assets f d m p}
    {s : Lane m p} {e : Departure s} {r : Link A e d n}
    {q o : Thin.Choice (Fin p)}

/-! The first fill reads the two component rows of each displacement.
The second fill addresses the marked old pivots via the prepared
subfamily. Neither call materializes a logical finite set. -/
namespace Rows

open Link


theorem order (v : ℕ) (hv : v=k) (h : v*2 = Fintype.card (Line k))
    (i : Fin (v*2)) : OnlineFeed.position h i = (⟨i.divNat.val,i.divNat.isLt.trans_eq hv⟩,i.modNat) := by
  subst k
  have hs : ((⟨v,id⟩ : Queue.Stream (Fin v)).plane ⟨2,id⟩).Sorted Address.key :=
    Queue.Stream.plane_sorted (Budget.sortedI v)
  exact Budget.position hs i

@[macro_inline] def rows {y : Code A (Mat (Line k) (Fin p))}
    (v : ℕ) (hv : v=k) (z : EC y c a) (hc : a+1 ≤ c) :
    Budget.Source (Code.get y) c 0 where
  size := v*2
  card := by simp [Line,hv]
  cell i j := by
    rw [order v hv]
    exact (z.atIdx (⟨i.divNat.val,i.divNat.isLt.trans_eq hv⟩,i.modNat) hc).atIdx j (by omega)

variable {H : Draft.Shape e.flight.ledger}
    {y : Code A (Top e q)}

@[macro_inline] def earlier
    (v : Trip e) (x : Budget.Payment H) (z : Files r c a) (hc : a+1 ≤ c) :
    Budget.Source (oldAt r H) c 0 := by
  let hs := x.valid.extra
  refine ⟨x.plan.extra.count 0,(Budget.ordered_paid hs).card,?_⟩
  intro i j
  change EC (Code.get r.old.baseR (s.origin.forest.inPivot _) j) c 0
  rw [← Budget.input_ok v.crew.origin.start hs]
  let r := hs.valid.point 0 i
  let t := (r,opposite (v.crew.origin.start.physical.read r).pivot.2)
  exact (z.old.baseR.atIdx t hc).atIdx j (by omega)

@[macro_inline] def source (v : Trip e) : OnlineCache.Source s.r :=
  ⟨v.crew.cols.fin,v.crew.cols.addr,v.crew.cols.listing,v.crew.cols.fee,
    v.crew.finalMap,v.crew.finalOK⟩

variable {I J : Type} [fi : Fintype I] [Fintype J] [ki : Address I] [Address J]
    [DecidableEq I] [DecidableEq J]
    {u : Code A (Mat I (Fin p))} {l₀ : Bank A J (Fin p)} {i : I → Fin p}

/-- Feed the extension with the actual address decoder of the incumbent
pivots. The equality carries no operational cost. -/
@[macro_inline] def feed
    (z : Blueprint f j c t)
    (g : Address I) (hg : g = ki) (fin : Unit → Fintype I)
    (L : @Listing I g) (hl : @Listing.fee I g L ≤ 32)
    (h : I → Fin p) (hi : h=i)
    (w : EC u c a) (t₀ : Budget.Source l₀ c 0)
    (hc : 65536+a ≤ c) :
    FF (@Rates.fill _ _ _ f j A I (Fin p) J _ _ _ _ _ _ ki _ _ i (Code.get u) l₀) c 32768 := by
  subst i
  refine Eq.mp (congrArg₂ (fun g₀ : Address I => fun a : Fintype I =>
    letI := a
    letI := g₀
    FF (f.fill j h (Code.get u) l₀) c 32768) hg (Subsingleton.elim (fin ()) fi)) ?_
  letI := fin ()
  letI := g
  letI := L
  exact OnlineFeed.fillFF (y:=Code.get u) (z₀:=l₀) z.feedKit z.hfeedKit z.chips z.hx h
    (fun i j => (w.atIdx i (by omega)).atIdx j (by omega))
    t₀.size t₀.card t₀.cell hl (by change 1 ≤ 32; decide) (by omega) (by omega)

@[macro_inline] def first
    (v : Trip e) (z : Blueprint f j c t) (x : Files r c a) (hc : 65536+a ≤ c) :
    FF (enroll f j r) c 32768 :=
  feed (ki:=s.keyJ) z v.crew.cols.addr v.crew.cols.correct (fun _ => v.crew.cols.fin)
    v.crew.cols.listing v.crew.cols.fee
    v.crew.finalMap v.crew.finalOK x.old.west
    (rows v.size v.acquired x.incoming (by omega)) hc

@[macro_inline] def second
    (v : Trip e) (z : Blueprint f j c t) (x : Files r c a) (q : Thin.Choice (Fin p))
    (g : Arrangement (entry e q)) (u : Budget.Payment H)
    {y : Code A (Top e q)} (w : EC y c a) (hc : 65536+a+2 ≤ c) :
    FF (feedMore f j r H y) c 32768 := by
  letI old₀ : Address s.J := v.crew.cols.addr
  letI tab₀ : Listing s.J := v.crew.cols.listing
  have hh : Listing.fee (First e q) ≤ 32 := by
    change OnlineRename.fee v.crew.cols+1+1 ≤ 32
    rw [v.crew.rightFee]
    decide
  exact feed (ki:=@Address.instSum s.J (Fin q.1) s.keyJ (Address.instFin q.1)) z (inferInstance : Address (First e q))
    (congrArg (fun k : Address s.J => letI := k; (inferInstance : Address (First e q)))
      v.crew.cols.correct) (fun _ => letI := v.crew.cols.fin; inferInstance)
    inferInstance hh
    g.key g.keyed (w.seq EC.fst) (earlier v u x (by omega)) (by omega)

end Rows
end Rank2.OnlinePost

