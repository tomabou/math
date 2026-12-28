import GMP.Panels.BagAdvance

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

noncomputable def closed (ε : Bool) : Finset h.Group :=
  univ.filter fun g => ∃ J, g = .inl J ∧ B.Closed ε J

variable {ε : Bool}

theorem closed_iff : g ∈ B.closed ε ↔ ∃ J, g = .inl J ∧ B.Closed ε J := by
  simp only [closed,mem_filter,mem_univ,true_and]

theorem peak_closed : Sum.inl J ∈ B.closed ε ↔ B.Closed ε J := by simp [B.closed_iff]

theorem closed_active (e : g ∈ B.closed ε) : 0 < B.count g := by
  obtain ⟨J,rfl,pos,_⟩ := B.closed_iff.mp e
  exact pos

theorem closed_s : B.closed false = univ.filter (fun g => ∃ J, g = Sum.inl J ∧ 0 < B.count g) := by
  ext g
  simp only [B.closed_iff,Closed,mem_filter,mem_univ,true_and,eq_self,true_or,and_true]
  constructor <;> rintro ⟨J,rfl,hJ⟩ <;> exact ⟨J,rfl,hJ⟩

theorem open_t : ¬B.Closed true J ↔ B.height J < k+1 := by
  have cap := h.start_le (h.peak J)
  simp only [Closed,height,Bool.true_eq_false,false_or]
  omega

theorem bound_s (ε : Bool) : (B.closed ε).card ≤ B.days*(2*k+1) := by
  let image := univ.image (fun i => (B.log.slot i).group)
  have sub : B.closed ε ⊆ image := by
    intro g mg
    obtain ⟨i,eq,_⟩ := B.log.tallest (B.closed_active mg)
    exact mem_image.mpr ⟨i,mem_univ _,eq⟩
  apply (card_le_card sub).trans
  apply Finset.card_image_le.trans
  rw [card_univ,Fintype.card_prod,Fintype.card_fin,Scene.Day.card]

def Bounded (ε : Bool) := (B.closed ε).card ≤ if ε then B.days else B.days*(2*k+1)

theorem empty (h : FrozenChart G s t k a) (ε : Bool) :
    h.emptyBag.closed ε = ∅ := by
  apply eq_empty_of_forall_notMem
  exact fun g mg => (h.emptyBag.closed_active mg).ne' (h.empty_count _)

theorem empty_bounded (h : FrozenChart G s t k a) (ε : Bool) :
    h.emptyBag.Bounded ε := by
  unfold Bounded
  rw [empty,card_empty]
  exact Nat.zero_le _

end Bag
end GMP.Panels.FrozenChart
