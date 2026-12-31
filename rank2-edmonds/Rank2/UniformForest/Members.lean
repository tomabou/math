import Rank2.UniformForest.Grouping

/-! The concrete owner directories realise the static forest and
connected-subproblem indices. All conversions to large label types are
specifications; only points and their small offsets enter a program. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}

open Forest
variable {Y : Memory m p}

open Slots Internal Bundle

namespace Saved
variable {u₀ : Saved m p}

namespace Grouped
variable {d : Book m m} (h : u₀.Grouped d)

include h in
theorem indices (i : u₀.model.nodes) (v : Fin m) :
    d.owners.get v = some (atRoot u₀.model i) ↔ u₀.model.forest.set i v = true := by
  rw [h.owner,← u₀.part_eq i v,part,decide_eq_true_iff]
  rfl

theorem covers (i : u₀.model.nodes) :
    Covers (h.valid.embedding (atRoot u₀.model i)) (u₀.model.forest.set i) :=
  h.valid.covers _ (h.indices i)

include h in
theorem size (i : u₀.model.nodes) :
    d.count (atRoot u₀.model i) = Forest.count (u₀.model.forest.set i) :=
  h.valid.cardinal _ (h.indices i)

theorem local_index (i : u₀.model.nodes) {v : Fin m} (hv : u₀.model.forest.set i v = true) :
    (d.find (atRoot u₀.model i) v).val = some (Component.locate (h.covers i) v hv).val :=
  h.valid.lookup _ (h.indices i) hv

end Grouped
namespace Roots
variable {d : Book m 1} (h : u₀.Roots d)

def order : Fin (d.count 0) ↪ Fin m := h.valid.embedding 0

theorem listed (k : Fin (d.count 0)) : u₀.root (h.order k) = true :=
  (h.root _).mp (h.valid.belongs 0 k).1

theorem lists (i : u₀.model.nodes) : ∃ k, h.order k = atRoot u₀.model i :=
  h.valid.occurrence 0 ((h.root _).mpr ((u₀.root_iff _).mpr ⟨i,rfl⟩))

noncomputable def label (k : Fin (d.count 0)) : u₀.model.nodes :=
  ((u₀.root_iff _).mp (h.listed k)).choose

theorem label_root (k : Fin (d.count 0)) : atRoot u₀.model (h.label k) = h.order k :=
  ((u₀.root_iff _).mp (h.listed k)).choose_spec

theorem bijection : Function.Bijective h.label := by
  refine ⟨fun i j e => h.order.injective ?_,fun i => ?_⟩
  · rw [← h.label_root,← h.label_root,e]
  · obtain ⟨k,hk⟩ := h.lists i
    exact ⟨k,distinct_roots u₀.model ((h.label_root k).trans hk)⟩

noncomputable def equiv : Fin (d.count 0) ≃ u₀.model.nodes :=
  Equiv.ofBijective h.label h.bijection

include h in
theorem number : d.count 0 = Fintype.card u₀.model.nodes := by
  simpa using Fintype.card_congr h.equiv

theorem index (i : u₀.model.nodes) :
    (d.find 0 (atRoot u₀.model i)).val = some (h.equiv.symm i).val := by
  let k := h.equiv.symm i
  have he : h.order k = atRoot u₀.model i := by
    rw [← h.label_root]
    exact congrArg (atRoot u₀.model) (h.equiv.apply_symm_apply i)
  rw [← he]
  exact (h.valid.belongs _ _).2

end Roots
end Saved
end Rank2.UniformForest
