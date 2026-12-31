import Rank2.OnlineLocal.Guard
import Rank2.Online.Transform
import Rank2.OnlineBatch.Cache
import Rank2.Large.Augment
import Rank2.Large.Deliver

/-! Online offering of columns to a delayed pivot dictionary. The
current cardinality and the resulting insertion are both computed
during the operation and covered by the complete pivot search. -/
set_option autoImplicit false
namespace Rank2.Online
open Large Listing
variable {E I L : Type} [Fintype E] [Fintype I] [Fintype L]
    [Address E] [Address I] [Address L] [Listing E] [Listing I] [Listing L]
    {s c : ℕ} {m : MM.Product E I (Fin s)}

omit [Listing E] in
theorem Toll.scanAll {A : Wire} (q : E → Code A Flag) :
    Toll (Flow.scanAll q) (Fintype.card E) := by
  rw [Flow.scanAll,← Finset.card_univ,← length_ordered]
  exact Toll.seekAll _ _

namespace Batch
open Large.Residual
variable [DecidableEq E]

@[macro_inline] def cachePush (e : EC m c 0) (k : ℕ) (j : E)
    (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EC (push m k j) c (fee E+fee I+12) := by emit_ec [e,@cacheEntry,@cacheAppend]

@[macro_inline] def eligible (s : ℕ) (j : E) (hc : 4 ≤ c := by decide) :
    EC (Residual.eligible (I:=I) (s:=s) j) c 0 := by emit_ec

omit [Listing E] [Listing I] [Address I] [DecidableEq E] in
theorem offer_price (m : MM.Product E I (Fin s)) (J : Finset E) :
    Toll (offer m J Finset.univ) (Fintype.card E) := by
  unfold offer
  refine Toll.bind (n:=0) (Toll.scanAll _) ?_
  rintro (_|j)
  · exact Toll.exec _ (AtLeast.none _)
  exact Toll.exec _ (AtLeast.none _)

@[macro_inline] def cacheOfferRaw (e : EC m c 0) (J : Finset E)
    (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF (offer m J Finset.univ) (c+1) (2*fee E+fee I+18+1+1) := by
  refine EF'.prepareEq (view:=id) (c:=c) (fun _ => measure J)
    (i:=J.card) (by rw [measure_eq];rfl) (measure_work J) (by rw [measure_eq];rfl)
    ?_ (Toll.weaken (offer_price m J) (Finset.card_le_univ J))
  intro k hk
  rw [offer,← hk]
  refine EF'.mono (c:=c) (a:=1+fee E+1+(fee E+fee I+13)+1) ?_ le_rfl (by omega)
  refine EF'.bind (view:=id) (a:=1+fee E+1) (b:=fee E+fee I+13) ?_ ?_
  · exact EF.scanAll (fun j => eligible _ j (by omega)) (by omega)
  rintro (_|j)
  · exact (EF.exec EC.fst none).mono le_rfl (by omega)
  exact EF.exec (cachePush e k j hc) (some j)

structure ProductBox (E I : Type) (s : ℕ) where
  work : MM.Product E I (Fin s)

@[noinline, nospecialize] def cacheOfferExec {K : Type} [Field K] [DecidableEq K]
    (guarded : Guard (ProductBox E I s)) (e : EC guarded.spec.work c 0) (J : Finset E)
    (hc : 2*fee E+fee I+64 ≤ c) (h : K → ℕ) (x : Storage (Packet E I s) K) :=
  (cacheOfferRaw e J hc).run h x

@[noinline, nospecialize] def cacheOfferJob (guarded : Guard (ProductBox E I s))
    (e : EC guarded.spec.work c 0) (J : Finset E)
    (hc : 2*fee E+fee I+64 ≤ c) :
    EF (offer guarded.spec.work J Finset.univ) (c+1) (2*fee E+fee I+18+1+1) :=
  { run := fun h x => cacheOfferExec guarded e J hc h x
    ok := (cacheOfferRaw e J hc).ok
    same := (cacheOfferRaw e J hc).same }

@[macro_inline] def cacheOffer (e : EC m c 0) (J : Finset E)
    (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF (offer m J Finset.univ) (c+1) (2*fee E+fee I+18+1+1) :=
  Guard.call (P:=fun g : ProductBox E I s =>
      EC g.work c 0 → EF (offer g.work J Finset.univ) (c+1) (2*fee E+fee I+18+1+1))
    (fun g e => cacheOfferJob g e J hc)
    (ProductBox.mk m) e

@[macro_inline] def cacheAdd (e : EC m c 0) (J : Finset E) (x : I)
    (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF (Residual.add m J Finset.univ x) (c+1) (3*fee E+fee I+26) := by
  emit_ef [e,@cacheEntry,@cacheOffer]

@[macro_inline] def cacheSparse (e : EC m c 0) (J : Finset E) (v : L → I)
    (hc : 2*fee E+fee I+fee L+64 ≤ c := by decide) :
    EF (Residual.addSparse m J Finset.univ v) (c+1) (3*fee E+fee I+26) := by
  emit_ef [e,@cacheEntry,@cacheOffer]

omit [Listing E] [Listing I] [Address I] [DecidableEq E] in
theorem add_price (m : MM.Product E I (Fin s)) (J : Finset E) (x : I) :
    Toll (Residual.add m J Finset.univ x) (Fintype.card E) := by
  unfold Residual.add
  refine Toll.weaken (Toll.bind (m:=0) (Toll.exec _ (AtLeast.none _))
    (fun _ => offer_price m J)) (by omega)

def advance (J : Finset E) : Option E → Run (Finset E)
  | none => .step J 8
  | some j => addFresh j J

omit [Fintype E] [Listing E] in
theorem advance_ok (J : Finset E) (r : Option E) : (advance J r).val=gain J r ∧
    (advance J r).work ≤ listCost 1 J.card ∧ (advance J r).peak=0 := by
  cases r with
  | none =>
    refine ⟨rfl,?_,rfl⟩
    have h := Nat.mul_le_mul_right (J.card+1) (show 2 ≤ limit J.card by unfold limit;omega)
    rw [listCost,Nat.mul_assoc 512]
    change 8 ≤ _
    omega
  | some i => exact ⟨addFresh_eq ..,addFresh_work ..,rfl⟩

@[macro_inline] def cacheAdvance (e : EC m c 0) (J : Finset E) (x : I)
    (hc : 2*fee E+fee I+64 ≤ c := by decide) :
    EF ((Residual.add m J Finset.univ x).map (gain J)) (c+1+1)
      (3*fee E+fee I+26+1+1) :=
  EF'.transform (cacheAdd e J x hc) (advance J) (fun r => (advance_ok J r).1)
    (fun r => (advance_ok J r).2.1) (fun r => (advance_ok J r).2.2)
    (AtLeast.weaken (Toll.finish (add_price m J x)) (Finset.card_le_univ _))

end Batch
end Rank2.Online
