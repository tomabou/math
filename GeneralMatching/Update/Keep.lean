import GeneralMatching.Update.Lift

/-! 残す節点の判定。価格が正の非葉の真の子孫は全て変化しない。 -/
namespace GM
open Finset Move
noncomputable section

def kept (F : Tree) (p : ℕ → Money) := F.I.filter fun i => i ∈ F.leaves ∨ 0 < p i
def newTop (F : Tree) (U : Nodes) := Parts.owner (F.frontier U) F.D
def record (F : Tree) (G : Network) (c p : ℕ → Money) (U : Nodes) :=
  G.E.filter fun e => newTop F U (G.a e) ≠ newTop F U (G.b e) ∧ charge F G.toEnds p e = c e

def observe (F : Tree) (G : Network) (c p : ℕ → Money) :=
  (kept F p,record F G c p (kept F p))

abbrev Frozen (F : Tree) (r : ℕ → Money) (i : ℕ) :=
  ∀ j ∈ F.D i, j ≠ i → r j = 0

structure Change (F : Tree) (G : Network) (K : Cycles) (R : Nodes)
    (c y : ℕ → Money) (L : ℕ) (w : ℕ → ℕ) (b r : ℕ → Money) (x : ℕ → ℕ) : Prop
    extends Start F G K R c y, Bounds F G c y L w b r x where
  positive : ∀ i ∈ F.R, 0 < w i
  frozen : ∀ i ∈ F.branch, r i < y i → Frozen F r i

variable {F : Tree} {G : Network} {K : Cycles} {R U : Nodes}
  {c y p b r : ℕ → Money} {L : ℕ} {w x : ℕ → ℕ} {i j e : ℕ}

@[simp] theorem mem_kept : i ∈ kept F p ↔ i ∈ F.I ∧ (i ∈ F.leaves ∨ 0 < p i) := mem_filter

theorem mem_record (h : F.Keep U) :
    e ∈ record F G c p U ↔ e ∈ G.E ∧ External h.prune G.toEnds e ∧ Tight F G.toEnds c p e :=
  mem_filter

theorem Start.change {d : Twin.Objective} {l : Twin.Clauses} {m : Twin.Clause → ℕ} {z}
    (h : Start F G K R c y) (t : Target F L w d) (row : Rows F G c y l)
    (sol : Twin.Solves d l m z) (pos : 0 < L) (hw : ∀ i ∈ F.R, 0 < w i) :
    Change F G K R c y L w (inc z) (push F y (dec F z)) (coeff G (slack F G.toEnds c y) m) := by
  obtain ⟨bd,eq⟩ := moved t row h.leaves sol pos
  exact ⟨h,bd,hw,fun _ hi lt _ hj ne =>
    moved_zero ((row.ok h.leaves).mp sol.valid) hi lt hj ne⟩

namespace Change
variable (h : Change F G K R c y L w b r x)
include h

theorem after : Dual F G c (updated F y b r) := h.toShift.dual h.dual

theorem fixed (hi : i ∈ F.R) (hb : 0 < b i) (hj : j ∈ F.D i) : r j = 0 :=
  h.toBounds.exclusive h.positive hi hb hj

theorem cases_pos (hs : 0 < updated F y b r i) :
    (i ∈ F.R ∧ 0 < b i) ∨ r i < y i := by
  by_cases ha : i ∈ F.R
  · rcases (h.inc _ ha).eq_or_lt with he|he
    · rw [updated,adjust,slice,if_pos ha,←he,zero_sub,←sub_eq_add_neg] at hs
      exact .inr (sub_pos.mp hs)
    · exact .inl ⟨ha,he⟩
  rw [updated,adjust,slice,if_neg ha,zero_sub,←sub_eq_add_neg] at hs
  exact .inr (sub_pos.mp hs)

theorem below (hi : i ∈ kept F (updated F y b r)) : Frozen F r i := by
  obtain ⟨ha,hl|hs⟩ := mem_kept.mp hi
  · intro j hj ne; rw [Tree.leaf_set hl] at hj; exact (ne (mem_singleton.mp hj)).elim
  by_cases ht : i ∈ F.leaves
  · intro j hj ne; rw [Tree.leaf_set ht] at hj; exact (ne (mem_singleton.mp hj)).elim
  rcases h.cases_pos hs with ⟨hr,hb⟩|lt
  · exact fun _ hj _ => h.fixed hr hb hj
  · exact h.frozen _ (Tree.mem_branch.mpr ⟨ha,ht⟩) lt

omit h in
theorem below_eq (hi : i ∈ F.I) (fr : Frozen F r i) (hj : j ∈ F.D i) (ne : j ≠ i) :
    updated F y b r j = y j := by
  have nr : j ∉ F.R := fun hr => ne (Tree.root_ne hr hi hj).symm
  rw [updated,adjust,slice,if_neg nr,fr _ hj ne,sub_zero,add_zero]

theorem keep : F.Keep (kept F (updated F y b r)) := by
  refine ⟨filter_subset _ _,fun _ hi => mem_kept.mpr ⟨F.leaves_sub hi,.inl hi⟩,?_⟩
  intro i hi j hj
  by_cases he : j = i
  · exact he.symm ▸ hi
  have ha := (mem_kept.mp hi).1
  have hv := F.sub _ ha hj
  refine mem_kept.mpr ⟨hv,or_iff_not_imp_left.mpr (fun hn => ?_)⟩
  rw [below_eq ha (h.below hi) hj he]
  exact h.inner j (Tree.mem_branch.mpr ⟨hv,hn⟩) (fun hr => he (Tree.root_ne hr ha hj).symm)

theorem gone (hi : i ∈ F.I) (hn : i ∉ kept F (updated F y b r)) :
    updated F y b r i = 0 := by
  have hb := h.keep.branch_removed hi hn
  exact le_antisymm (not_lt.mp (fun a => hn (mem_kept.mpr ⟨hi,.inr a⟩))) (h.after.sign _ hb)

theorem kept_load (hi : i ∈ kept F (updated F y b r)) : volume F G x i ≤ 2*L := by
  obtain ⟨ha,hl|hs⟩ := mem_kept.mp hi
  · exact h.spare _ ha (.inl hl)
  rcases h.cases_pos hs with ⟨hr,hb⟩|lt
  · have := h.raise _ hr hb; omega
  · exact h.spare _ ha (.inr lt)

end Change
end
end GM
