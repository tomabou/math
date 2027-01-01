import GeneralMatching.Data.Sequence

/-! 試行の準備。新規の閉路には子から、その他には自身から印を集める。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {p : Indices} {a : Bits} {b : Reals} {c r z : ℕ → Money}


def childMarks (n : ℕ) (b : Reals) (v : Ports) :=
  ((verts v).map (Trie.price n b)).sum
def strength (n : ℕ) (a : Bits) (b : Reals) (v : Named) : ℕ × ℝ :=
  let d := Trie.price n b v.1
  (v.1,if markedAt n a v.1 then childMarks n b v.2 + 1 else if decide (d ≤ 0) then 1 else d)
def weights (n : ℕ) (u : Stage) :=
  build n u.1 (strength n u.2.2.1 u.2.2.2.2.1)

theorem childMarks_spec (d : Design F G K) (sm : Short n F.I)
    (h : MarksAt n b t) (hi : i ∈ F.I) :
    childMarks n b (K i) = ((∑ j ∈ F.C i, t j : ℕ):ℝ) := by
  rw [childMarks,(d.child_order hi).sum,Nat.cast_sum]
  exact sum_congr rfl fun _ hj => h _ (sm _ (F.kids _ hi hj))

theorem strength_spec (d : Design F G K) (sm : Short n F.I)
    (h : MarksAt n b t) (f : Mask n a N) (hi : i ∈ F.I) :
    strength n a b (named K i) = (i,(weight F N t i:ℝ)) := by
  by_cases hn : i ∈ N
  · simp [strength,named,weight,bonus,carried,block,f _ (sm _ hi),hn,
      childMarks_spec d sm h hi]
  · simp [strength,named,weight,bonus,carried,block,f _ (sm _ hi),hn,h i (sm i hi)]
    split <;> simp_all only [Nat.cast_zero,add_zero,zero_add]

abbrev Access := Indices × Indices × Reals × List ℕ

def access (n : ℕ) (u : Stage) : Access :=
  let p := parents n u.1
  (p,tops n p u.1,weights n u,rootIds n p u.1)

structure Tables (n : ℕ) (F : Tree) (N : Nodes) (t : ℕ → ℕ) (s : Access) : Prop where
  parent : IndexOf n s.1 (F.I\F.R) F.parent
  top : RealizesAt n s.2.1 F.I F.top
  mass : RealizesAt n s.2.2.1 F.I (fun i => (weight F N t i:ℝ))
  roots : Catalog F.R id s.2.2.2

namespace Current
variable (h : Current n G u F K T N m y t D) (s : Space n Q G)
include h s

theorem access_ok : Tables n F N t (access n u) := by
  have sm := s.room h.space
  have par := parents_ok h.order h.base.toDesign sm
  exact ⟨par,tops_ok h.order par sm,
    h.order.list.build sm (fun _ hi => strength_spec h.base.toDesign sm h.count h.fresh hi),
    rootIds_ok h.order par sm⟩

theorem small_weight (hi : i ∈ F.R) : weight F N t i ≤ Q := by
  have a := h.parts.carried_out h.marks h.base.odd hi
  have b : (F.tips i).card ≤ G.V.card := by
    rw [←h.base.leaves]; exact card_le_card inter_subset_right
  have := s.small
  omega

theorem counts : u.1.length ≤ Q ∧ cells u.1 ≤ Q := by
  have b := h.order.list.bound (fun i hi => (mem_range.mp (h.space hi)).trans_le s.small)
  exact ⟨b,(h.order.count h.base.toDesign).trans b⟩

end Current

variable {s : Access}

theorem Tables.locate (h : Tables n F N t s) (hi : i ∈ F.I) :
    GM.locate n s.2.1 i = F.top i := h.top.lookup hi _

theorem Tables.weight (h : Tables n F N t s) (hi : i ∈ F.I) :
    Trie.price n s.2.2.1 i = (GM.weight F N t i:ℝ) := h.mass.price hi

def priorId (n : ℕ) (p : Indices) (i : ℕ) :=
  if existsAt n p i then varId (locate n p i) else auxId i

theorem priorId_eq (par : IndexOf n p (F.I\F.R) F.parent) (sm : Short n F.I)
    (hi : i ∈ F.I) : priorId n p i = above F i := by
  simp only [priorId,par.test hi sm,above]
  split_ifs <;> first | rfl | contradiction | rw [par.child hi ‹_›]

end
end GM

