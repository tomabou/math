import GMP.Panels.KeyRegular
import GMP.Panels.PfAway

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


theorem outside_deadline (l : x ∈ h.members J.val) (r : y ∉ h.members J.val) :
    h.prices.deadline x y = 2*(k:ℤ)+1 := by
  apply h.separate_deadline
  intro i hi m
  rw [← h.common_top (h.peak J) hi l m]
  exact r

theorem split_deadline (edge : Cross (h.members J.val) e) :
    h.prices.deadline e.1 e.2 = 2*(k:ℤ)+1 := by
  by_cases m : e.1 ∈ h.members J.val
  · exact outside_deadline (J := J) m fun v => edge (iff_of_true m v)
  have r := not_not.mp (fun v => edge (iff_of_false m v))
  apply h.separate_deadline
  intro i hi u v
  rw [← h.common_top (h.peak J) hi r v] at u
  exact m u

theorem partner (full : OnSupport t B.W M) (J : h.Peak) :
    ∃ v ∈ B.W \ h.members J.val, HasCover t.A ((B.W \ h.members J.val).erase v) ∧
      B.height J + h.level v = 2*k+1 := by
  have tight := B.counts.tight full
  obtain ⟨e,⟨me,cr⟩,_⟩ := tight.unique_crossing (h.pos (h.peak J).1)
  obtain ⟨mv,cover⟩ := Pf.elsewhere full (B.counts.crossing full (h.peak J).1) me cr
  refine ⟨_,mv,cover,?_⟩
  have budget := tight.1 _ me
  rw [UMP.Frozen.Chart.slack,split_deadline (J := J) cr,← Pf.alternate,
    h.price_level,h.price_level,B.counts.level full (h.peak J).1 me cr] at budget
  rw [B.height_target]
  omega


end Bag
end GMP.Panels.FrozenChart

