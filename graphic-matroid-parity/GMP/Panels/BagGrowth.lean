import GMP.Panels.BagPush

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

variable {q : h.Batch}

theorem same_part (ok : q.Regular B.table) {g : h.Group}
    (eq : (B.insertDay ok).count g = B.count g) :
    part h.group (B.insertDay ok).proposal g = part h.group B.proposal g := by
  by_cases pos : 0 < B.count g
  · obtain ⟨i,rfl,e⟩ := B.log.tallest pos
    obtain ⟨j,old⟩ := (B.log.tail q).1 i
    have top : ((B.insertDay ok).log.slot j).step =
        (B.insertDay ok).log.height ((B.insertDay ok).log.slot j).group := by
      change ((B.log.push q).slot j).step =
        (B.insertDay ok).count ((B.log.push q).slot j).group
      rw [old,eq]
      exact e
    have l := (B.insertDay ok).reg.part_at top
    change _ = (B.log.slot i) at old
    have known : (B.insertDay ok).log.slot j = B.log.slot i := old
    rw [known] at l
    exact l.trans (B.reg.part_at e).symm
  have e := Nat.eq_zero_of_not_pos pos
  exact ((B.insertDay ok).log.quiet (eq.trans e)).trans (B.log.quiet e).symm

theorem growth (ok : q.Regular B.table) :
    Grow h.group B.proposal (B.insertDay ok).proposal := by
  intro g
  rcases (B.count_mono ok g).eq_or_lt with eq|lt
  · exact .inl (B.same_part ok eq.symm).symm
  right
  rw [B.size,(B.insertDay ok).size]
  exact lt

theorem final_item (ok : q.Regular B.table) {i : Scene.Day.Cell k}
    (last : (q.slot i).step = (B.insertDay ok).count (q.slot i).group) :
    (q.slot i).signal ≠ 0 ∧
      part h.group (B.insertDay ok).proposal (q.slot i).group = (q.slot i).payload := by
  have head : (B.insertDay ok).log.slot ((0 : Fin (B.days+1)),i) = q.slot i := B.log.head_slot q i
  have top : ((B.insertDay ok).log.slot ((0 : Fin (B.days+1)),i)).step =
      (B.insertDay ok).log.height ((B.insertDay ok).log.slot ((0 : Fin (B.days+1)),i)).group := by
    rw [head]
    exact last
  have v := (B.insertDay ok).reg.exposed top
  have l := (B.insertDay ok).reg.part_at top
  rw [head] at l v
  exact ⟨v,l⟩

end Bag
end GMP.Panels.FrozenChart
