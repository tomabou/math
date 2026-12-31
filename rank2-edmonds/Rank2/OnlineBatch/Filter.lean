import Rank2.OnlineBatch.Scans

/-! A collected list is a sublist of its source in every physical run.
If it is viewed as a set, the nodup proof allows passing its list
representation directly to the next stage. No deduplication is run. -/
set_option autoImplicit false
namespace Rank2.Online
open Large
variable {I J α : Type} {A B : Wire} {a c : ℕ}

@[macro_inline] def EF'.repack {p : Flow A B α} {v : I → α} {w : J → α}
    (e : EF' p v c a) (f : I → J) (hf : ∀ i, w (f i)=v i) :
    EF' p w c (a+1) where
  run h x :=
    let u := e.run h x
    ⟨(f u.val.1,u.val.2),u.work+16,u.peak⟩
  ok := by
    intro K _ _ N h x y hx
    obtain ⟨s,u,ht,hr,hc⟩ := e.ok h hx
    simp only [hf]
    exact ⟨s,u,ht,hr,hc.charge (show 16 ≤ 16384 by decide)⟩
  same := fun h g x => ⟨congrArg (fun r => (f r.1,r.2)) (e.same h g x).1,
    congrArg (·+16) (e.same h g x).2⟩

abbrev Piece (l : List I) := {s : List I // s.Sublist l}

variable [Fintype I] {p : I → Code A Flag}

theorem Toll.gather (p : I → Code A Flag) (l : List I) :
    Toll (Flow.gather p l) l.length := by
  induction l with
  | nil => exact Toll.ret _
  | cons i l ih =>
    rw [Flow.gather,List.length_cons,Nat.add_comm l.length]
    exact Toll.test (ih.bind fun r => Toll.note _ (AtLeast.none _)) ih (AtLeast.none _)

namespace EF

@[macro_inline] def gatherPiece (e : ∀ i, EC (p i) c a) (l : List I)
    (hc : a+4 ≤ c := by decide) :
    EF' (Flow.gather p l) (fun s : Piece l => s.val) c 1 :=
  descendList (P:=fun r => EF' (Flow.gather p r) (fun s : Piece r => s.val) c 1)
    (fun _ => by
      rw [Flow.gather]
      exact EF'.ret (view:=fun s : Piece [] => s.val) ⟨[],.slnil⟩)
    (fun i r ih => by
      rw [Flow.gather]
      refine EF'.mono (a:=0) ?_ le_rfl (Nat.zero_le _)
      refine EF'.test (b:=3) (d:=2) (e i) (fun _ => ?_) (fun _ => ?_) (by omega)
      · refine (ih ()).bind (b:=1) ?_
        intro s
        exact EF'.note (view:=fun t : Piece (i::r) => t.val)
          (EC.addr i (by omega)) ⟨i::s.val,s.property.cons_cons i⟩
      exact (ih ()).repack (fun s => ⟨s.val,s.property.cons i⟩) (fun _ => rfl)) l


variable [Address I] [Listing I]

@[macro_inline] def collectAll (e : ∀ i, EC (p i) (c-Listing.fee I) a)
    (hc : a+Listing.fee I+4 ≤ c := by decide) :
    EF (Flow.collectAll p) c (2+Listing.fee I+1) := by
  refine EF'.mono (c:=c-Listing.fee I+Listing.fee I) ?_ (by omega) le_rfl
  refine EF'.enumerate (I:=I) (c:=c-Listing.fee I) (a:=2) ?_ ?_
  · intro l hl
    rw [Flow.collectAll,← hl]
    exact (gatherPiece e l (by omega)).repack (fun s => s.val) (fun _ => rfl)
  rw [Flow.collectAll,← Finset.card_univ,← length_ordered]
  exact Toll.gather _ _

omit [Address I] [Listing I] [Fintype I] in
theorem to_set [DecidableEq I] {l : List I} (h : l.Nodup) :
    (⟨l,h⟩ : Finset I) = l.toFinset := by
  ext i
  change i ∈ l ↔ _
  exact List.mem_toFinset.symm

@[macro_inline] def collectSet [DecidableEq I]
    (e : ∀ i, EC (p i) (c-Listing.fee I) a)
    (hc : a+Listing.fee I+4 ≤ c := by decide) :
    EF ((Flow.collectAll p).map List.toFinset) c (2+Listing.fee I+1) := by
  refine EF'.mono (c:=c-Listing.fee I+Listing.fee I) ?_ (by omega) le_rfl
  refine EF'.enumerate (I:=I) (c:=c-Listing.fee I) (a:=2) ?_ ?_
  · intro l hl
    rw [Flow.collectAll,← hl]
    have hn : l.Nodup := hl.symm ▸ nodup_ordered _
    exact (gatherPiece e l (by omega)).map
      (out:=id) (f:=List.toFinset) (fun s => ⟨s.val,hn.sublist s.property⟩)
      (fun s => to_set _)
  rw [Flow.collectAll,Flow.map,← Finset.card_univ,← length_ordered]
  exact Toll.bind (Toll.gather _ _) (fun _ => Toll.ret _)

end EF
end Rank2.Online
