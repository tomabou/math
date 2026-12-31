import Rank2.History.Prices

/-! An active owner has its own cell. A pending owner shares an
active cell one level up, with a bounded extra set of sites. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.History
open Matrix Transfer Pencil Reach Run Polynomial Forest
variable {m k d w b h n r i j : ℕ} {K : Type} [Field K] {S P : Area m}

structure Owner (m : ℕ) where
  level : ℕ
  base : ℕ
  offset : Area m
  visits : ℕ

structure Shelf (m k : ℕ) where
  size : ℕ
  item : ℕ → Owner m
  cell : ℕ → Cell m k

structure Handle (m : ℕ) where
  key : ℕ
  hops : ℕ
  part : Area m
  past : Area m

def seed (m : ℕ) : Handle m := ⟨0,0,∅,∅⟩

namespace Shelf
variable {a a' a'' : Shelf m k} {t : Handle m}

def active (a : Shelf m k) (i : ℕ) := (a.item i).visits = k
instance (a : Shelf m k) (i : ℕ) : Decidable (a.active i) := Nat.decEq _ _

def room (a : Shelf m k) (i : ℕ) := (a.cell (a.item i).base).table.area ∪ (a.item i).offset

structure Valid (a : Shelf m k) : Prop where
  positive : 0 < k
  visits : ∀ i, i < a.size → (a.item i).visits ≤ k
  base : ∀ i, i < a.size → (a.item i).base < a.size
  known : ∀ i, i < a.size → a.active (a.item i).base
  direct : ∀ i, i < a.size → a.active i → (a.item i).base = i ∧ (a.item i).offset = ∅
  upper : ∀ i, i < a.size → ¬ a.active i → (a.item i).level = (a.item (a.item i).base).level+1
  length : ∀ i, i < a.size → (a.item i).offset.card ≤ strip k
  bound : ∀ i, i < a.size → a.active i → (a.cell i).Bound (a.item i).level

structure Well (a : Shelf m k) (n : ℕ) (t : Handle m) : Prop where
  key : t.key < a.size
  less : t.hops < k
  earned : t.hops ≤ (a.item t.key).visits
  depth : (a.item t.key).level*k + t.hops ≤ n
  small : t.part.card ≤ packet k*t.hops
  included : t.past ⊆ a.room t.key ∪ t.part

structure Grows (a a' : Shelf m k) : Prop where
  size : a.size ≤ a'.size
  level : ∀ i, i < a.size → (a'.item i).level = (a.item i).level
  visits : ∀ i, i < a.size → (a.item i).visits ≤ (a'.item i).visits
  more : ∀ i, i < a.size → a.room i ⊆ a'.room i

theorem Well.mono (ht : a.Well n t) (hn : n ≤ r) : a.Well r t :=
  { ht with depth := ht.depth.trans hn }

theorem Grows.keep (ha : a.Grows a') (ht : a.Well n t) : a'.Well n t :=
  ⟨ht.key.trans_le ha.size,ht.less,ht.earned.trans (ha.visits _ ht.key),
    by rw [ha.level _ ht.key]; exact ht.depth,ht.small,
    ht.included.trans (Finset.union_subset_union (ha.more _ ht.key) (Finset.Subset.refl _))⟩

theorem Grows.refl (a : Shelf m k) : a.Grows a :=
  ⟨le_rfl,fun _ _ => rfl,fun _ _ => le_rfl,fun _ _ => Finset.Subset.refl _⟩

theorem Grows.trans (ha : a.Grows a') (hb : a'.Grows a'') : a.Grows a'' :=
  ⟨ha.size.trans hb.size,fun _ hi => (hb.level _ (hi.trans_le ha.size)).trans (ha.level _ hi),
    fun _ hi => (ha.visits _ hi).trans (hb.visits _ (hi.trans_le ha.size)),
    fun _ hi => (ha.more _ hi).trans (hb.more _ (hi.trans_le ha.size))⟩

def init (m k : ℕ) : Shelf m k :=
  ⟨1,fun _ => ⟨0,0,∅,k⟩, fun _ => Cell.blank _ _⟩

theorem initial (hk : 0 < k) : Valid (init m k) := by
  constructor <;> simp [init,active,hk,Cell.blank_bound]

theorem seeded (hk : 0 < k) : Well (init m k) 0 (seed m) := by
  constructor <;> simp [init,seed,hk]

def weight (a : Shelf m k) (i : ℕ) :=
  if a.active i then (a.cell i).mem.potential else (a.item i).visits*credit k

def reserve (a : Shelf m k) := ∑ i ∈ Finset.range a.size, a.weight i

theorem initial_reserve (m k : ℕ) : (init m k).reserve ≤ bank k := by
  simp only [reserve,init,weight,active,ite_true,Finset.sum_range_one]
  exact cost_max _

theorem Valid.room_eq (ha : a.Valid) (hi : i < a.size) (hc : a.active i) :
    a.room i = (a.cell i).table.area := by
  obtain ⟨hb,hr⟩ := ha.direct _ hi hc
  rw [room,hb,hr,Finset.union_empty]

theorem Valid.up (ha : a.Valid) (hi : i < a.size) :
    (a.item (a.item i).base).level ≤ (a.item i).level := by
  by_cases he : a.active i
  · rw [(ha.direct _ hi he).1]
  · have := ha.upper _ hi he; omega
end Shelf
end Rank2.Local.History
