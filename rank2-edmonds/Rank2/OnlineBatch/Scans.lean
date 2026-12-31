import Rank2.Online.Connector
import Rank2.Online.Composite
import Rank2.Large.Order

/-! Complete scans run in key order. A visit always incurs the source
conditional tick. This pays both the preparation and the loop control. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {A : Wire} {I : Type} {p : I → Code A Flag} {c a : ℕ}

theorem Toll.seekAll (p : I → Code A Flag) (l : List I) :
    Toll (Flow.seekAll p l) l.length := by
  induction l with
  | nil => exact Toll.ret _
  | cons i l ih =>
    rw [Flow.seekAll,List.length_cons]
    exact ih.bind fun _ => Toll.test (Toll.ret _) (Toll.ret _) (AtLeast.none _)

theorem AtLeast.anyAllL (p : I → Code A Flag) (l : List I) :
    AtLeast (Large.anyAllL p l) l.length := by
  induction l with
  | nil => exact AtLeast.none _
  | cons i l ih =>
    intro K _ _ h x
    simp only [Large.anyAllL,Code.run,Run.bind,Run.pure,Run.step,List.length_cons]
    have hh := ih h x
    omega

theorem AtLeast.tally (p : I → Code A Flag) (l : List I) :
    AtLeast (Large.tally p l) l.length := by
  induction l with
  | nil => exact AtLeast.none _
  | cons i l ih =>
    intro K _ _ h x
    simp only [Large.tally,Code.run,Run.bind,Run.step,List.length_cons]
    have hh := ih h x
    omega

namespace EF

@[macro_inline] def seekAll (e : ∀ i, EC (p i) (c-1) a) (l : List I)
    (hc : a+3 ≤ c := by decide) : EF (Flow.seekAll p l) c 1 :=
  descendList (P:=fun r => EF (Flow.seekAll p r) c 1)
    (fun _ => by rw [Flow.seekAll];exact EF.ret none)
    (fun i r ih => by
      rw [Flow.seekAll]
      refine (ih ()).bindRight (d:=c-1) (n:=1) (b:=0) ?_ ?_ (by omega) (by omega)
      · intro j
        exact EF'.test (e i) (fun _ => EF.ret _) (fun _ => EF.ret _) (by omega)
      intro j
      exact Toll.test (Toll.ret _) (Toll.ret _) (AtLeast.none _)) l

@[macro_inline] def scanAll [Fintype I] [Address I] [Listing I]
    (e : ∀ i, EC (p i) (c-Listing.fee I-1) a)
    (hc : a+Listing.fee I+3 ≤ c := by decide) :
    EF (Flow.scanAll p) c (1+Listing.fee I+1) := by
  refine EF'.mono (c:=c-Listing.fee I+Listing.fee I) ?_ (by omega) le_rfl
  refine EF'.enumerate (I:=I) (c:=c-Listing.fee I) (a:=1) ?_ ?_
  · intro l hl
    rw [Flow.scanAll,← hl]
    exact seekAll e l (by omega)
  rw [Flow.scanAll,← Finset.card_univ,← length_ordered]
  exact Toll.seekAll _ _

end EF

namespace EC

@[macro_inline] def anyAllL (e : ∀ i, EC (p i) c a) (l : List I)
    (hc : a+5 ≤ c := by decide) : EC (Large.anyAllL p l) c (a+1) :=
  descendList (P:=fun r => EC (Large.anyAllL p r) c (a+1))
    (fun _ => by
      rw [Large.anyAllL]
      exact (EC.flag (c:=c) false (by omega)).mono le_rfl (Nat.zero_le _))
    (fun i r ih => by
      rw [Large.anyAllL]
      exact (e i).keep (EC.cond (EC.fst.seq (ih ())) (fun _ => EC.flag true (by omega))
        (fun _ => EC.snd) (by omega))) l

@[macro_inline] def tally (e : ∀ i, EC (p i) c a) (l : List I)
    (hc : a+1 ≤ c := by decide) : EC (Large.tally p l) c 0 :=
  descendList (P:=fun r => EC (Large.tally p r) c 0)
    (fun _ => by
      rw [Large.tally]
      exact EC.number _ (by omega))
    (fun i r ih => by
      rw [Large.tally]
      exact EC.plus (EC.cond (e i) (fun _ => EC.number _ (by omega))
        (fun _ => EC.number _ (by omega)) (by omega)) (ih ()) (by omega)) l


variable [Fintype I] [Address I] [Listing I]

@[macro_inline] def anyAll (e : ∀ i, EC (p i) (c-Listing.fee I) a)
    (hc : a+Listing.fee I+5 ≤ c := by decide) :
    EC (Large.anyAll p) c (a+1+Listing.fee I+1) := by
  refine EC.mono (c:=c-Listing.fee I+Listing.fee I) ?_ (by omega) le_rfl
  refine EC.enumerate (I:=I) (c:=c-Listing.fee I) (a:=a+1) ?_ ?_
  · intro l hl
    rw [Large.anyAll,← hl]
    exact anyAllL e l (by omega)
  rw [Large.anyAll,← Finset.card_univ,← length_ordered]
  exact AtLeast.anyAllL _ _

@[macro_inline] def countAll (e : ∀ i, EC (p i) (c-Listing.fee I) a)
    (hc : a+Listing.fee I+1 ≤ c := by decide) :
    EC (Large.countAll p) c (0+Listing.fee I+1) := by
  refine EC.mono (c:=c-Listing.fee I+Listing.fee I) ?_ (by omega) le_rfl
  refine EC.enumerate (I:=I) (c:=c-Listing.fee I) (a:=0) ?_ ?_
  · intro l hl
    rw [Large.countAll,← hl]
    exact tally e l (by omega)
  rw [Large.countAll,← Finset.card_univ,← length_ordered]
  exact AtLeast.tally _ _

end EC

section Subsets
variable [Address I]

@[macro_inline] def EF.seekSet (e : ∀ i, EC (p i) (c-1-1) a) (s : Finset I)
    (hc : a+4 ≤ c := by decide) :
    EF (Flow.seekAll p (ordered s)) c 3 := by
  refine EF'.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EF'.subset (c:=c-1) (a:=1) s ?_ ?_
  · intro l hl
    rw [← hl]
    exact EF.seekAll e l (by omega)
  rw [← length_ordered]
  exact Toll.seekAll _ _

@[macro_inline] def EC.anySet (e : ∀ i, EC (p i) (c-1) a) (s : Finset I)
    (hc : a+6 ≤ c := by decide) :
    EC (Large.anyAllL p (ordered s)) c (a+1+1+1) := by
  refine EC.mono (c:=c-1+1) ?_ (by omega) le_rfl
  refine EC.subset (c:=c-1) (a:=a+1) s ?_ ?_
  · intro l hl
    rw [← hl]
    exact EC.anyAllL e l (by omega)
  rw [← length_ordered]
  exact AtLeast.anyAllL _ _

end Subsets
end Rank2.Online
