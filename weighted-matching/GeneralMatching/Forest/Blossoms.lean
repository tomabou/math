import GeneralMatching.Forest.Independent
import GeneralMatching.Forest.Pairing

/-! 奇閉路の指定と根の間の記録。辺の番号は常に原グラフのもの。 -/
namespace GM
open Finset
noncomputable section

abbrev Cycles := ℕ → Ports
def support (K : Cycles) (i : ℕ) := (ids (K i)).toFinset
def links (F : Tree) (K : Cycles) := F.branch.biUnion (support K)
def used (F : Tree) (K : Cycles) (T : Nodes) := T ∪ links F K

structure Design (F : Tree) (G : Network) (K : Cycles) : Prop where
  leaves : F.leaves = G.V
  empty : ∀ i ∈ F.leaves, K i = []
  cycle : ∀ i ∈ F.branch, Ring (joinsBelow F G.toEnds) (F.C i) (K i)
  valid : links F K ⊆ G.E

structure Frame (F : Tree) (G : Network) (K : Cycles) (T : Nodes) : Prop extends Design F G K where
  sub : T ⊆ G.E
  ext : Loopless (upper F G.toEnds) T
  indep : Independent (upper F G.toEnds) T

variable {F : Tree} {G : Network} {g : Ends} {K : Cycles} {T U : Nodes} {i j e a b v : ℕ}

@[simp] theorem mem_support : e ∈ support K i ↔ e ∈ ids (K i) := List.mem_toFinset
@[simp] theorem mem_links : e ∈ links F K ↔ ∃ i ∈ F.branch, e ∈ support K i := mem_biUnion
@[simp] theorem mem_used : e ∈ used F K T ↔ e ∈ T ∨ e ∈ links F K := mem_union

namespace Tree

def child (F : Tree) (i : ℕ) := Parts.owner (F.C i) F.D
def lower (F : Tree) (i : ℕ) (g : Ends) := g.rename (F.child i)

theorem child_eq (hi : i ∈ F.I) (ha : a ∈ F.C i) (hv : v ∈ F.D a) : F.child i v = a :=
  (F.split _ hi).owner_eq ha hv

theorem lower_joins (hi : i ∈ F.I) (ha : a ∈ F.C i) (hb : b ∈ F.C i)
    (h : joinsBelow F g a e b) : (F.lower i g).joins a e b :=
  h.imp (fun t => ⟨child_eq hi ha t.1,child_eq hi hb t.2⟩)
    (fun t => ⟨child_eq hi ha t.1,child_eq hi hb t.2⟩)

theorem below_of_upper (ha : g.a e ∈ F.I) (hb : g.b e ∈ F.I)
    (h : (upper F g).joins a e b) : joinsBelow F g a e b := by
  change (F.top (g.a e) = a ∧ F.top (g.b e) = b) ∨
    (F.top (g.b e) = a ∧ F.top (g.a e) = b) at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨located ha,located hb⟩
  · exact .inr ⟨located hb,located ha⟩

theorem upper_joins (ha : a ∈ F.R) (hb : b ∈ F.R) (h : joinsBelow F g a e b) :
    (upper F g).joins a e b :=
  h.imp (fun t => ⟨top_eq ha t.1,top_eq hb t.2⟩)
    (fun t => ⟨top_eq ha t.1,top_eq hb t.2⟩)

theorem lower_edge (hi : i ∈ F.I) (h : Between F g i e) :
    F.child i (g.a e) ∈ F.C i ∧ F.child i (g.b e) ∈ F.C i ∧
    g.a e ∈ F.D (F.child i (g.a e)) ∧ g.b e ∈ F.D (F.child i (g.b e)) ∧
    (F.lower i g).out e := by
  obtain ⟨a,ha,b,hb,ne,r⟩ := h
  have out := (lower_joins hi ha hb r).ne ne
  refine ⟨?_,?_,?_,?_,out⟩ <;> rcases r with ⟨hu,hv⟩|⟨hu,hv⟩ <;>
    first | rw [child_eq hi ha hu]; assumption | rw [child_eq hi hb hv]; assumption

theorem between_unique (hi : i ∈ F.I) (hj : j ∈ F.I)
    (h : Between F g i e) (k : Between F g j e) : i = j :=
  anti hj ((meeting hi h hj).mp (deeper hj k)) ((meeting hj k hi).mp (deeper hi h))

theorem not_external (hi : i ∈ F.I) (h : Between F g i e) : ¬ External F g e :=
  fun he => no_common he hi (deeper hi h).1 (deeper hi h).2

end Tree

namespace Design

theorem ends (h : Design F G K) (he : e ∈ G.E) : G.a e ∈ F.I ∧ G.b e ∈ F.I := by
  have bd := G.bounds e he
  rw [←h.leaves] at bd
  exact ⟨F.leaves_sub bd.1,F.leaves_sub bd.2⟩

theorem upper (h : Design F G K) : Within (GM.upper F G.toEnds) F.R G.E :=
  fun _ he => ⟨Tree.index (h.ends he).1,Tree.index (h.ends he).2⟩

theorem odd (h : Design F G K) : F.OddTree := by
  constructor <;> intro i hi <;> rw [(h.cycle _ hi).card]
  · exact Nat.odd_iff.mpr (h.cycle _ hi).odd
  · exact (h.cycle _ hi).size

theorem length (h : Design F G K) (hi : i ∈ F.I) : (K i).length = (F.C i).card := by
  by_cases hl : i ∈ F.leaves
  · rw [h.empty _ hl,(Tree.mem_leaf.mp hl).2]; rfl
  exact (h.cycle _ (Tree.mem_branch.mpr ⟨hi,hl⟩)).card.symm

theorem lower (h : Design F G K) (hi : i ∈ F.branch) :
    Ring (F.lower i G.toEnds).joins (F.C i) (K i) :=
  (h.cycle _ hi).change fun _ ha _ _ _ hb => Tree.lower_joins (F.branch_sub hi) ha hb

theorem between (h : Design F G K) (hi : i ∈ F.branch) (he : e ∈ support K i) :
    Between F G.toEnds i e := (h.cycle _ hi).link (mem_support.mp he)

theorem internal (h : Design F G K) (he : e ∈ links F K) : ¬External F G.toEnds e := by
  obtain ⟨i,hi,t⟩ := mem_links.mp he
  exact Tree.not_external (F.branch_sub hi) (h.between hi t)

theorem restrict (h : Design F G K) (k : Tree.Keep F U) : Design k.prune G K := by
  have br : k.prune.branch ⊆ F.branch := by rw [k.prune_branch]; exact inter_subset_right
  refine ⟨k.prune_leaves.trans h.leaves,by rw [k.prune_leaves]; exact h.empty,
    fun i hi => h.cycle _ (br hi),?_⟩
  exact (biUnion_subset_biUnion_of_subset_left (support K) br).trans h.valid

end Design

theorem Frame.valid_used (h : Frame F G K T) : used F K T ⊆ G.E := union_subset h.sub h.valid

end
end GM
