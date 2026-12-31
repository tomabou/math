import Rank2.History.Request

/-! Storing into one position preserves every existing handle, even
those which share its cell through a pending owner. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}

theorem balance (hi : i < a.size) (hs : a'.size = a.size)
    (hw : ∀ j, j ≠ i → a'.weight j = a.weight j) :
    a'.reserve + a.weight i = a.reserve + a'.weight i := by
  have hm := Finset.mem_range.mpr hi
  have he := Finset.sum_congr (s₁:=(Finset.range a.size).erase i) rfl
    (fun j hj => hw j (Finset.mem_erase.mp hj).1)
  rw [reserve,reserve,hs,← Finset.sum_erase_add _ a'.weight hm,
    ← Finset.sum_erase_add _ a.weight hm,he]
  exact add_right_comm _ _ _

def save (a : Shelf m k) (i : ℕ) (c : Cell m k) : Shelf m k :=
  ⟨a.size,Function.update a.item i ⟨(a.item i).level,i,∅,k⟩,Function.update a.cell i c⟩

@[simp] theorem saved (a : Shelf m k) (i : ℕ) (c : Cell m k) : (a.save i c).active i := by
  simp [active,save]

theorem save_at (hi : j ≠ i) : (a.save i c).item j = a.item j := Function.update_of_ne hi _ _

theorem save_cell (hi : j ≠ i) : (a.save i c).cell j = a.cell j := Function.update_of_ne hi _ _

@[simp] theorem save_level (a : Shelf m k) (i j : ℕ) (c : Cell m k) :
    ((a.save i c).item j).level = (a.item j).level := by
  by_cases he : j = i <;> simp [he,save]

theorem save_status (hi : j ≠ i) : (a.save i c).active j ↔ a.active j := by
  rw [active,active,save_at hi]

theorem Valid.save (ha : a.Valid) (hi : i < a.size) (hc : c.Bound (a.item i).level) :
    (a.save i c).Valid := by
  refine ⟨ha.positive,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    by_cases he : j = i
    · simp [Shelf.save,he]
    rw [save_at he]; exact ha.visits j hj
  · intro j hj
    by_cases he : j = i
    · simpa [Shelf.save,he] using hi
    rw [save_at he]; exact ha.base j hj
  · intro j hj
    by_cases he : j = i
    · subst j; simp [active,Shelf.save]
    rw [save_at he]
    by_cases hx : (a.item j).base = i
    · rw [hx]; exact saved ..
    exact (save_status hx).mpr (ha.known _ hj)
  · intro j hj h
    by_cases he : j = i
    · simp [he,Shelf.save]
    rw [save_at he]; exact ha.direct _ hj ((save_status he).mp h)
  · intro j hj h
    have he : j ≠ i := by rintro rfl; exact h (saved ..)
    rw [save_level,save_level,save_at he]
    exact ha.upper _ hj (mt (save_status he).mpr h)
  · intro j hj
    by_cases he : j = i
    · simp [he,Shelf.save]
    rw [save_at he]; exact ha.length _ hj
  · intro j hj h
    by_cases he : j = i
    · simpa [he,Shelf.save] using hc
    rw [save_cell he,save_level]; exact ha.bound _ hj ((save_status he).mp h)

theorem Valid.grow_save (ha : a.Valid) (hi : i < a.size)
    (hl : a.room i ⊆ c.table.area) : a.Grows (a.save i c) := by
  refine ⟨le_rfl,fun _ _ => save_level ..,?_,?_⟩
  · intro j hj
    by_cases he : j = i
    · simpa [he,Shelf.save] using ha.visits _ hi
    rw [save_at he]
  · intro j hj
    by_cases he : j = i
    · subst j; simpa [room,Shelf.save] using hl
    rw [room,room,save_at he]
    by_cases hx : (a.item j).base = i
    · have hi' : a.active i := hx ▸ ha.known _ hj
      rw [ha.room_eq hi hi'] at hl
      rw [hx]
      simp only [Shelf.save,Function.update_self]
      exact Finset.union_subset_union hl (Finset.Subset.refl _)
    · rw [save_cell hx]

theorem save_reserve (hi : i < a.size) (c : Cell m k) :
    (a.save i c).reserve + a.weight i = a.reserve + c.mem.potential := by
  have he := balance (a':=a.save i c) hi rfl (fun j hj => by simp [weight,active,save,hj])
  simpa [weight,active,save] using he

end Shelf
end Rank2.Local.History
