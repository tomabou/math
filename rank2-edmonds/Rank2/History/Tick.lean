import Rank2.History.Write

/-! Each pending owner collects one credit per query. Upon the k-th
query it must receive its own record. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}
namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m} {c : Cell m k} {Y : Archive k}

def due (a : Shelf m k) (i : ℕ) := (a.item i).visits+1 = k
instance (a : Shelf m k) (i : ℕ) : Decidable (a.due i) := Nat.decEq _ _

def tick (a : Shelf m k) (i : ℕ) : Shelf m k :=
  { a with item := fun j => { a.item j with visits := if j = i then Nat.min k ((a.item i).visits + 1) else (a.item j).visits } }

theorem Valid.tick_status (ha : a.Valid) (hi : i < a.size) (hd : ¬ a.due i) (j : ℕ) :
    (a.tick i).active j ↔ a.active j := by
  by_cases he : j = i
  · subst j
    have := ha.visits _ hi
    unfold due at hd
    simp only [active,tick,ite_true]
    change min k ((a.item i).visits+1) = k ↔ _
    omega
  · simp only [active,tick,he,ite_false]

theorem Valid.tick (ha : a.Valid) (hi : i < a.size) (hd : ¬ a.due i) :
    (a.tick i).Valid := by
  have he := ha.tick_status hi hd
  refine ⟨ha.positive,?_,ha.base,fun j hj => (he _).mpr (ha.known _ hj),
    fun j hj h => ha.direct _ hj ((he _).mp h),
    fun j hj h => ha.upper _ hj (mt (he _).mpr h),ha.length,fun j hj h => ha.bound _ hj ((he _).mp h)⟩
  intro j hj
  by_cases hh : j = i
  · simp [Shelf.tick,hh]
  · simpa [Shelf.tick,hh] using ha.visits j hj

theorem Valid.grow_tick (ha : a.Valid) (hi : i < a.size) : a.Grows (a.tick i) := by
  refine ⟨le_rfl,fun _ _ => rfl,?_,fun _ _ => Finset.Subset.refl _⟩
  intro j hj
  by_cases he : j = i
  · have := ha.visits _ hi
    simp [Shelf.tick,he,this]
  · simp [Shelf.tick,he]

theorem Valid.tick_reserve (ha : a.Valid) (hi : i < a.size) (hd : ¬ a.due i) :
    (a.tick i).reserve ≤ a.reserve + credit k := by
  have he := balance (a':=a.tick i) hi rfl (fun j hj => by simp [weight,active,Shelf.tick,hj])
  have h₀ : (a.tick i).weight i ≤ a.weight i + credit k := by
    simp only [weight,ha.tick_status hi hd]
    by_cases hx : a.active i
    · simp [hx,Shelf.tick]
    · simp only [hx,ite_false,Shelf.tick,ite_true]
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ (min_le_right ..)
  omega

theorem Valid.paid (_ha : a.Valid) (hi : i < a.size) (hd : a.due i)
    (hu : c.mem.potential ≤ (a.cell (a.item i).base).mem.potential) :
    (a.save i c).reserve +
      ((a.cell (a.item i).base).mem.potential - c.mem.potential) ≤ a.reserve + credit k := by
  have he := save_reserve hi c
  have hn : ¬ a.active i := by unfold due at hd; unfold active; omega
  have hw : a.weight i + credit k = bank k := by
    rw [weight,ite_eq_right hn,← Nat.succ_mul,show (a.item i).visits.succ=k from hd]; rfl
  have hh := cost_max (a.cell (a.item i).base).mem
  omega

end Shelf
end Rank2.Local.History
