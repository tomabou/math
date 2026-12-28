import GMP.Panels.BagPolicy

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)

variable {q : h.Batch} {ε : Bool}

def authorized (ε : Bool) (q : h.Batch) := ∀ i, B.usable ε (q.slot i)

theorem closed_mono (ok : q.Regular B.table) (old : B.Closed ε J) :
    (B.insertDay ok).Closed ε J :=
  ⟨old.1.trans_le (B.count_mono ok _),old.2.imp_right (fun e => e.trans (B.height_mono ok J))⟩

theorem new_head (ok : q.Regular B.table)
    (gain : B.count (.inl J) < (B.insertDay ok).count (.inl J)) :
    ∃ i, (q.slot i).group = .inl J ∧
      (q.slot i).key = some ((B.insertDay ok).anchor J ((Nat.zero_le _).trans_lt gain)) ∧
      (q.slot i).step = (B.insertDay ok).count (.inl J) := by
  obtain ⟨i,g,e⟩ := (B.interval ok).mpr ⟨gain,le_rfl⟩
  have last : (q.slot i).step = (B.insertDay ok).count (q.slot i).group := by rw [g,e]
  obtain ⟨x,key,_,_⟩ := Draft.named (B.final_item ok last).1 g
  have head : (B.insertDay ok).HeadAt J x := by
    have a : (B.insertDay ok).log.slot ((0 : Fin (B.days+1)),i) = q.slot i :=
      B.log.head_slot q i
    exact ⟨_,by rw [a,g],by rw [a,e],by rw [a,key]⟩
  exact ⟨i,g,key.trans (congrArg some
    ((B.insertDay ok).head_unique head ((B.insertDay ok).head _))),e⟩

theorem anchor_permitted (ok : q.Regular B.table) (legal : B.authorized ε q)
    (used : 0 < (B.insertDay ok).count (.inl J)) :
    B.permits J ((B.insertDay ok).anchor J used) := by
  rcases (B.count_mono ok (.inl J)).eq_or_lt with same|gain
  · have old := used.trans_eq same.symm
    have head := B.head_same ok same.symm (B.head old)
    rw [(B.insertDay ok).head_unique ((B.insertDay ok).head _) head]
    exact B.permits_own old
  obtain ⟨i,group,key,_⟩ := B.new_head ok gain
  exact ((legal i).2 _ group).2 _ key

theorem permits_back (ok : q.Regular B.table) (legal : B.authorized ε q)
    (new : (B.insertDay ok).permits J x) : B.permits J x := by
  by_cases z : B.count (.inl J) = 0
  · exact B.vacant_permits z x
  have used := (Nat.pos_of_ne_zero z).trans_le (B.count_mono ok _)
  exact B.permits_nested (B.height_mono ok J) used (B.anchor_permitted ok legal used) new

theorem survives (ok : q.Regular B.table) (legal : B.authorized ε q)
    (new : (B.insertDay ok).sense ε r) : B.sense ε r := by
  rcases t : h.unpack r with _|z|d
  · rw [sense,t] at new
    contradiction
  · exact (B.at_root t).mpr (B.free_mono ok (((B.insertDay ok).at_root t).mp new))
  have enabled := ((B.insertDay ok).at_draft t).mp new
  apply (B.at_draft t).mpr
  refine ⟨(B.count_mono ok _).trans_lt enabled.1,fun J e => ?_⟩
  exact ⟨mt (B.closed_mono ok) (enabled.2 J e).1,
    fun x eq => B.permits_back ok legal ((enabled.2 J e).2 x eq)⟩

end Bag
end GMP.Panels.FrozenChart

