import Rank2.Large.Neighborhood

/-! Partitions by explicit neighbourhood lists. Even after a group
becomes inactive it is never split. This gives a bound on the union
of all labels ever requested by one fixed batch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Finset

structure Zones (X : Type) where
  active : Finset X
  group : X → Finset X

namespace Zones
variable {X : Type} {p q r : Zones X} {a : ℕ} {x y : X}

structure Valid (p : Zones X) (a : ℕ) : Prop where
  self : ∀ x, x ∈ p.group x
  same : ∀ x y, y ∈ p.group x → p.group y = p.group x
  kept : ∀ x y, y ∈ p.group x → x ∈ p.active → y ∈ p.active
  size : ∀ x, (p.group x).card ≤ a

structure Later (p q : Zones X) : Prop where
  down : q.active ⊆ p.active
  grow : ∀ x, p.group x ⊆ q.group x

theorem Later.refl (p : Zones X) : Later p p :=
  ⟨fun _ h => h,fun _ _ h => h⟩

theorem Later.trans (h : Later p q) (h' : Later q r) : Later p r :=
  ⟨h'.down.trans h.down, fun i => (h.grow i).trans (h'.grow i)⟩

theorem Valid.flip (h : Valid p a) (hy : y ∈ p.group x) : x ∈ p.group y := by
  rw [h.same x y hy]; exact h.self _

theorem Valid.shared (h : Valid p a) (hy : y ∈ p.group x) :
    y ∈ p.active ↔ x ∈ p.active := ⟨h.kept _ _ (h.flip hy),h.kept _ _ hy⟩

theorem Valid.separate (h : Valid p a) (he : y ∉ p.group x) :
    Disjoint (p.group x) (p.group y) := by
  rw [disjoint_left]
  intro z hz hz'
  exact he (by rw [← h.same _ _ hz,h.same _ _ hz']; exact h.self _)

theorem Valid.saturated (h : Valid p a) (hx : x ∈ p.active) : p.group x ⊆ p.active :=
  fun _ hy => h.kept _ _ hy hx

variable [DecidableEq X]

def start (S : Finset X) : Zones X := ⟨S,fun x => {x}⟩

omit [DecidableEq X] in
theorem start_ok (S : Finset X) (ha : 0 < a) : (start S).Valid a := by
  constructor
  · intro x; simp [start]
  · intro x y hy; rw [show y = x from mem_singleton.mp hy]
  · intro x y hy; rw [show y = x from mem_singleton.mp hy]; exact id
  · intro x; simpa [start]

def cover (p : Zones X) (B : Finset X) := B.biUnion p.group

theorem cover_le (h : Valid p a) (B : Finset X) : (p.cover B).card ≤ B.card*a :=
  card_biUnion_le_card_mul _ _ _ fun i _ => h.size i

theorem Later.cover (h : Later p q) (B : Finset X) : p.cover B ⊆ q.cover B := by
  intro x hx
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨y,hy,h.grow y he⟩

theorem Valid.cover_group (h : Valid p a) {B : Finset X} (hx : x ∈ p.cover B) :
    p.group x ⊆ p.cover B := by
  obtain ⟨y,hy,he⟩ := mem_biUnion.mp hx
  rw [h.same y x he]
  exact fun z hz => mem_biUnion.mpr ⟨y,hy,hz⟩

theorem Valid.cover_self (h : Valid p a) {B : Finset X} (hx : x ∈ B) :
    x ∈ p.cover B := mem_biUnion.mpr ⟨x,hx,h.self x⟩

def clean (p : Zones X) (S : Finset X) :=
  p.active.filter (fun x => Disjoint (p.group x) S)

theorem clean_le (p : Zones X) (S : Finset X) : p.clean S ⊆ p.active :=
  filter_subset _ _

theorem Valid.clean_disjoint (h : Valid p a) (S : Finset X) :
    Disjoint (p.clean S) S :=
  disjoint_left.mpr fun x hx => disjoint_left.mp (mem_filter.mp hx).2 (h.self x)

theorem Valid.clean_saturated (h : Valid p a) {S : Finset X} (hx : x ∈ p.clean S) :
    p.group x ⊆ p.clean S := by
  intro y hy
  obtain ⟨ha,hd⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨h.kept _ _ hy ha,(h.same x y hy).symm ▸ hd⟩

theorem Valid.lost (h : Valid p a) {S F : Finset X}
    (hs : S \ p.active ⊆ p.cover F) : S \ p.clean F ⊆ p.cover F := by
  intro z hz
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  by_cases ha : z ∈ p.active
  · have hd : ¬Disjoint (p.group z) F := fun hd => hz' (mem_filter.mpr ⟨ha,hd⟩)
    obtain ⟨y,hy,hf⟩ := not_disjoint_iff.mp hd
    exact mem_biUnion.mpr ⟨y,hf,h.flip hy⟩
  · exact hs (mem_sdiff.mpr ⟨hz,ha⟩)

def refresh (p : Zones X) (F : Finset X) (D : X → Finset X) :=
  let S := p.clean F
  Zones.mk S (fun i => if i ∈ S then D i else p.group i)

theorem fresh {F : Finset X} {D : X → Finset X} (hx : x ∈ p.clean F) :
    (p.refresh F D).group x = D x := ite_eq_left hx

theorem stale {F : Finset X} {D : X → Finset X} (hx : x ∉ p.clean F) :
    (p.refresh F D).group x = p.group x := ite_eq_right hx

end Zones
end Rank2.Large
