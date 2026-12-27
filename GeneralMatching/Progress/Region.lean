import GeneralMatching.Perturb.Trial
import GeneralMatching.Marks.Code

/-!
補題 2 の分解から、更新の計数に必要な性質を切り出す。
Market.V は D の成分に属する頂点全体、Market.D はその成分の番号。
-/
namespace GM
open Finset Marks
noncomputable section

def Marks.Market.members (m : Market) (j : ℕ) := m.V.filter fun v => m.c v = j
def Marks.Market.deficit (m : Market) := m.D.card - m.A.card

structure Region (g : Ends) (V T : Nodes) (m : Market) : Prop where
  left : m.A ⊆ V
  right : m.V ⊆ V
  dis : Disjoint m.A m.V
  odd : ∀ j ∈ m.D, Odd (m.members j).card
  wall : ∀ i ∈ m.V, ∀ j, g.adj T i j →
    (j ∈ m.V ∧ m.c j = m.c i) ∨ (j ∈ m.A ∧ m.R j (m.c i))

/-- A cycle contracted at the start of this trial still has its children's marks. -/
def block (F : Tree) (N : Nodes) (i : ℕ) : Nodes := if i ∈ N then F.C i else {i}

structure Partition (F : Tree) (G : Network) (R N : Nodes) (m : Market) : Prop where
  left : m.A ⊆ F.R
  right : m.D ⊆ F.R
  apart : Disjoint m.A m.D
  new : N ⊆ m.D
  branch : N ⊆ F.branch
  groups : ∀ j ∈ m.D, m.members j = block F N j
  touch : ∀ j ∈ m.D, ∀ i, (upper F G.toEnds).adj R j i → j ≠ i → i ∈ m.A
  reach : ∀ i ∈ m.A, ∀ j ∈ m.D, m.R i j → (upper F G.toEnds).adj R i j
  rest : ∃ M, Pairs (upper F G.toEnds) M (F.R \ (m.A ∪ m.D)) ∧ OnEdges R M

variable {g : Ends} {V T R N S J : Nodes} {m : Market} {i j v : ℕ} {F : Tree} {G : Network}

namespace Marks.Market

@[simp] theorem mem_members : v ∈ m.members i ↔ v ∈ m.V ∧ m.c v = i := mem_filter

theorem parts (m : Market) : Parts m.V m.D m.members := by
  apply Parts.members (fun _ _ => filter_subset _ _)
  · exact fun _ hv => ⟨_,m.belongs _ hv,mem_members.mpr ⟨hv,rfl⟩⟩
  · intro i _ j _ _ hi hj
    exact (mem_members.mp hi).2.symm.trans (mem_members.mp hj).2

theorem within (m : Market) : m.A.card ≤ m.D.card := by
  obtain ⟨_,ok⟩ := m.feasible
  exact ok.count

theorem deficit_eq (m : Market) : m.deficit + m.A.card = m.D.card :=
  Nat.sub_add_cancel m.within

theorem vacant_card {f} (h : Assign m.A m.D m.R f) :
    (vacant m.A m.D f).card = m.deficit := Nat.add_right_cancel (h.num.trans m.deficit_eq.symm)

end Marks.Market

theorem Region.out (h : Region g V T m) (trap : Trapped m.D m.R S J) (hi : i ∈ good m J)
    (a : g.adj T i j) :
    (j ∈ good m J ∧ m.c j = m.c i) ∨ j ∈ m.A \ S := by
  obtain ⟨hi,hn⟩ := mem_filter.mp hi
  rcases h.wall i hi j a with ⟨hj,eq⟩|⟨hj,hr⟩
  · exact .inl ⟨mem_filter.mpr ⟨hj,eq.symm ▸ hn⟩,eq⟩
  · exact .inr (mem_sdiff.mpr ⟨hj,fun hs => hn (trap _ hs _ (m.belongs _ hi) hr)⟩)

namespace Partition
variable (p : Partition F G R N m)

theorem in_block (hi : i ∈ F.R) (hv : v ∈ block F N i) : v ∈ F.D i := by
  unfold block at hv
  split at hv
  · exact Tree.child_in (F.roots hi) hv
  · rw [mem_singleton.mp hv]; exact F.self _ (F.roots hi)

theorem inside (h : Partition F G R N m) (hv : v ∈ m.V) : v ∈ F.I ∧ F.top v = m.c v := by
  have hd := m.belongs _ hv
  have ha : v ∈ block F N (m.c v) := by rw [←h.groups _ hd]; exact Market.mem_members.mpr ⟨hv,rfl⟩
  exact ⟨F.sub _ (F.roots (h.right hd)) (in_block (h.right hd) ha),
    Tree.top_eq (h.right hd) (in_block (h.right hd) ha)⟩

theorem actual (h : Partition F G R N m) (hi : i ∈ F.R) (hv : v ∈ block F N i)
    (hm : v ∈ m.V) : i ∈ m.D := by
  have eq := (Tree.top_eq hi (in_block hi hv)).symm.trans (h.inside hm).2
  exact eq.symm ▸ m.belongs _ hm

theorem new_old (p : Partition F G R N m) (hi : i ∈ m.A) : i ∉ N :=
  fun hn => disjoint_left.mp p.apart hi (p.new hn)

end Partition
end
end GM
