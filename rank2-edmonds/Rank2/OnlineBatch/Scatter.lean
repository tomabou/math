import Rank2.OnlineBatch.Decks
import Rank2.Large.CoordScatter

/-! Rewrite a masked compact row into its ambient coordinates. Each
lookup in the inverse dictionary and each update are both charged. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large CompactIndex
variable {m c a : ℕ} {G : Finset (Fin m)} {A B : Wire}
    {E I : Type} [Fintype E] [Fintype I] [DecidableEq E]

theorem scatter_price (f : I → E) (l : List I) :
    AtLeast (CompactIndex.scatter f l) l.length := by
  induction l with
  | nil => exact AtLeast.none _
  | cons i l ih =>
    intro K _ _ h x
    have hs := ih h x
    simp only [CompactIndex.scatter,Code.run,Run.bind_work,List.length_cons,Run.step]
    omega

@[macro_inline] def scatterList [Address E] [Address I] {f : I → E}
    (e : ∀ i, EC (Code.addr (A:=Vectors E I) (f i)) c a) (l : List I)
    (hc : a+4 ≤ c := by decide) :
    EC (CompactIndex.scatter f l) c 1 :=
  descendList (P:=fun l => EC (CompactIndex.scatter f l) c 1) (fun _ => EC.fst)
    (fun i _ next => by
      rw [CompactIndex.scatter]
      exact (EC.write (next ()) (e i) (EC.atIdx EC.snd i (by omega))
        (by omega)).mono le_rfl (by omega)) l

@[macro_inline] def Atlas.outer (t : Atlas G) (i : Line G.card)
    (p : Line m → Code A B) (e : ∀ j, EC (p j) c a) :
    EC (p (t.logical.outer i)) c (limit m+a+1) := by
  have h : Fintype.card (Fin G.card) ≤ m := by simpa using G.card_le_univ
  exact (EC.pull (p:=fun j : G => p (j.val,i.2)) (v:=id)
    t.location i.1 (fun j => e (j.val,i.2))).mono le_rfl (by have := limit_mono h;omega)

@[macro_inline] def Atlas.writeBack (t : Atlas G) (hc : limit m+8 ≤ c := by decide) :
    EC (CompactIndex.writeBack t.logical.outer) (c+3) 5 := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : Listing.fee (Line G.card) = 3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  have e := EC.enumerate (I:=Line G.card) (p:=CompactIndex.writeBack t.logical.outer)
    (c:=c) (a:=1) (fun l hl => by
      rw [CompactIndex.writeBack,← hl]
      exact scatterList (fun i => t.outer i Code.addr (fun j => EC.addr j (by omega)))
        l (by omega))
    (by rw [CompactIndex.writeBack,← Finset.card_univ,← length_ordered (Finset.univ : Finset (Line G.card))]
        exact scatter_price _ _)
  rw [hfee] at e
  rw [← keyed_eq t.count t.exact_size]
  exact e

@[macro_inline] def Atlas.select (t : Atlas G) (hc : limit m+12 ≤ c := by decide) :
    EF (CompactIndex.select t.logical) c 6 := by
  letI := keyed t.count t.exact_size
  letI := keyedList t.count t.exact_size
  have hfee : Listing.fee (Line G.card) = 3 := by
    change @Listing.fee _ _ (keyedList t.count t.exact_size) + 1 + 1 = 3
    simp only [keyed_fee]
  rw [CompactIndex.select,← keyed_eq t.count t.exact_size]
  have e := EF.collectSet (p:=fun i => Code.atIdx (A:=PutMask.Map (Line m)) .arg
    (t.logical.outer i)) (a:=limit m+0+1) (c:=c)
    (fun i => t.outer i (fun j => Code.atIdx .arg j)
      (fun j => EC.atIdx EC.arg j (by omega))) (by omega)
  rw [hfee] at e
  exact e

end Rank2.Online.Batch
