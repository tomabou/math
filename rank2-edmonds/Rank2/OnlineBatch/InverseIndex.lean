import Rank2.OnlineBatch.Keyed
import Rank2.OnlineBatch.Ordinal

/-! Invert the local numbering by a complete scan for each local slot.
Even the default element for a failed search comes from an explicit
enumeration. -/
set_option autoImplicit false
namespace Rank2.Online.Batch
open Large CompactIndex
variable {m c : ℕ} {G : Finset (Fin m)} {A : Wire}

def fallbackAt (G : Finset (Fin m)) (l : List G)
    (hl : l = ordered Finset.univ) (j : Fin G.card) : G :=
  l.head (by
    intro h
    have he : l.length=G.card := by simp [hl]
    rw [h,List.length_nil] at he
    have := j.isLt
    omega)

theorem fallbackAt_eq (G : Finset (Fin m)) (l : List G)
    (hl : l = ordered Finset.univ) : fallbackAt G l hl = CompactIndex.first G := by
  subst l;rfl

@[macro_inline] def labelFor (r : PositionMap G) (j : Fin G.card)
    (d : Fin G.card → G) (hd : d = CompactIndex.first G)
    (hc : limit (Fintype.card G)+8 ≤ c := by decide) :
    EF (CompactIndex.source (W:=A) (Slots.view id r) j) c 4 := by
  rw [CompactIndex.source,← hd]
  have e : EF (Flow.scanAll (W:=A) (CompactIndex.same (Slots.view id r) j)) c 3 :=
    EF.scanAll (fun i => compareAt (c:=c-1-1) r j i (by omega))
      (by change limit (Fintype.card G)+0+1+1+3 ≤ c;omega)
  exact e.map (out:=id) (fun o => o.getD (d j)) (fun _ => rfl)

theorem invert_price (r : G → Fin G.card) :
    Toll (CompactIndex.invert (W:=A) r) (Fintype.card G) := by
  rw [CompactIndex.invert]
  refine Toll.weaken (Toll.everyAll ?_ _) (by rw [Fintype.card_fin,Fintype.card_coe])
  intro j
  exact Toll.weaken (Toll.map (Toll.scanAll _) _) (Nat.zero_le _)

@[macro_inline] def locations (r : PositionMap G) (n : ℕ) (hn : n=G.card)
    (hc : limit (Fintype.card G)+8 ≤ c := by decide) :
    EF' (CompactIndex.invert (W:=A) (Slots.view id r)) (Slots.view id) (c+4+1) 9 := by
  refine EF'.enumerate (I:=G) (c:=c+4) (a:=7) ?_ (invert_price _)
  intro l hl
  let d := fallbackAt G l hl
  have hd : d = CompactIndex.first G := fallbackAt_eq _ _ _
  letI := keyed n hn
  letI := keyedList n hn
  have he := EF.initialize (p:=CompactIndex.source (W:=A) (Slots.view id r)) d
    (fun j => labelFor r j d hd hc) (by omega)
  rw [CompactIndex.invert,← hd,← keyed_eq n hn]
  have hfee : Listing.fee (Fin G.card)=1 := by
    change @Listing.fee _ _ (keyedList n hn)=1
    simp only [keyed_fee]
  rw [hfee] at he
  exact he

structure Atlas (G : Finset (Fin m)) where
  count : ℕ
  exact_size : count = G.card
  position : PositionMap G
  location : LocationMap G

def Atlas.logical (t : Atlas G) : CompactIndex.Book G :=
  ⟨Slots.view id t.position,Slots.view id t.location⟩

end Rank2.Online.Batch
