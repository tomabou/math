import WeightedMatching.Problem
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Range

/-!
# 無向多重グラフと解の仕様

頂点は 0 から n-1 まで。入力レコードの向きは保存し、制約では両端を
同じ頂点集合で調べる。出力は入力レコードのリストで、順番は任意。
-/

open WM (src dst number wt total)

namespace GM

abbrev Edge := WM.Edge ℝ
abbrev Edges := List Edge
abbrev Input := ℕ × Edges
abbrev Output := Option Edges × Edges

structure Graph where
  n : ℕ
  edges : Edges
  numbered : (edges.map number).Nodup
  bounds : ∀ e ∈ edges, src e < n ∧ dst e < n

def Graph.input (G : Graph) : Input := (G.n, G.edges)
def Graph.m (G : Graph) := G.edges.length

/-- Only used for inequalities on lists and for normalization of parallel edges. -/
def Graph.split (G : Graph) : WM.Instance ℝ := ⟨G.n, G.n, G.edges, G.numbered, G.bounds⟩

def ends (M : Edges) : List ℕ := M.map src ++ M.map dst

structure Matching (E M : Edges) : Prop where
  sub : M ⊆ E
  once : (ends M).Nodup

structure Perfect (G : Graph) (M : Edges) : Prop extends Matching G.edges M where
  cover : ∀ v < G.n, v ∈ ends M

def Best (E : Edges) (w : Edge → ℝ) (M : Edges) :=
  Matching E M ∧ ∀ P, Matching E P → total w P ≤ total w M

def Cheapest (G : Graph) (M : Edges) :=
  Perfect G M ∧ ∀ P, Perfect G P → total wt M ≤ total wt P

def Correct (G : Graph) (y : Output) : Prop :=
  (y.1 = none ↔ ¬ ∃ M, Perfect G M) ∧
  (∀ M, y.1 = some M → Cheapest G M) ∧ Best G.edges wt y.2

variable {G : Graph} {E M P : Edges} {e : Edge}

@[simp] theorem ends_length (M : Edges) : (ends M).length = 2*M.length := by
  simp [ends, two_mul]

@[simp] theorem mem_ends {v : ℕ} :
    v ∈ ends M ↔ v ∈ M.map src ∨ v ∈ M.map dst := List.mem_append

theorem ends_cons (e : Edge) (M : Edges) :
    (ends (e::M)).Perm (src e :: dst e :: ends M) :=
  List.Perm.cons _ List.perm_middle

theorem ends_mono (h : P ⊆ M) : ends P ⊆ ends M :=
  fun _ hv => mem_ends.mpr ((mem_ends.mp hv).imp (fun hu => List.map_subset _ h hu)
    (fun hu => List.map_subset _ h hu))

namespace Matching

theorem nil (E : Edges) : Matching E [] := ⟨List.nil_subset _, by simp [ends]⟩

theorem split (h : Matching E M) : WM.Matching E M := by
  obtain ⟨hl,hr,_⟩ := List.nodup_append.mp h.once
  exact ⟨h.sub, hl, hr⟩

theorem length_le (h : Matching E M) : M.length ≤ E.length := h.split.length_le_edges

theorem weaken (h : Matching E M) (he : E ⊆ P) : Matching P M :=
  ⟨h.sub.trans he,h.once⟩

theorem perm (h : Matching E M) (p : M.Perm P) : Matching E P :=
  ⟨p.symm.subset.trans h.sub, ((p.map src).append (p.map dst)).nodup_iff.mp h.once⟩

theorem of_sub (h : Matching E M) (hp : P.Sublist M) : Matching E P :=
  ⟨hp.subset.trans h.sub, h.once.sublist ((hp.map _).append (hp.map _))⟩

theorem filter (h : Matching E M) (f : Edge → Bool) : Matching E (M.filter f) :=
  h.of_sub List.filter_sublist

theorem cons_iff :
    Matching E (e::M) ↔ e ∈ E ∧ Matching E M ∧ src e ≠ dst e ∧
      src e ∉ ends M ∧ dst e ∉ ends M := by
  constructor
  · intro h
    obtain ⟨he,hs⟩ := List.cons_subset.mp h.sub
    have hn := (ends_cons e M).nodup_iff.mp h.once
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    exact ⟨he,⟨hs,hn.2.2⟩,hn.1.1,hn.1.2,hn.2.1⟩
  · rintro ⟨he,hm,hd,hl,hr⟩
    refine ⟨List.cons_subset.mpr ⟨he,hm.sub⟩,(ends_cons e M).nodup_iff.mpr ?_⟩
    simp only [List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨hd,hl⟩,hr,hm.once⟩

theorem nonloop (h : Matching E M) (he : e ∈ M) : src e ≠ dst e :=
  (cons_iff.mp (h.perm (List.perm_cons_erase he))).2.2.1

theorem covered (h : Matching G.edges M) : (ends M).toFinset ⊆ Finset.range G.n := by
  intro v hv
  apply Finset.mem_range.mpr
  rcases mem_ends.mp (List.mem_toFinset.mp hv) with h' | h'
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h'
    exact (G.bounds _ (h.sub ha)).1
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h'
    exact (G.bounds _ (h.sub ha)).2

theorem cap (h : Matching G.edges M) : 2*M.length ≤ G.n := by
  simpa only [List.toFinset_card_of_nodup h.once, ends_length, Finset.card_range]
    using Finset.card_le_card h.covered

theorem perfect_iff (h : Matching G.edges M) : Perfect G M ↔ 2*M.length = G.n := by
  have he : (ends M).toFinset.card = 2*M.length := by
    rw [List.toFinset_card_of_nodup h.once, ends_length]
  constructor
  · intro p
    have e := Finset.Subset.antisymm h.covered
      (fun v hv => List.mem_toFinset.mpr (p.cover v (Finset.mem_range.mp hv)))
    rw [← he,e,Finset.card_range]
  · intro hlen
    have e := Finset.eq_of_subset_of_card_le h.covered (by rw [Finset.card_range,he,hlen])
    exact ⟨h,fun v hv => List.mem_toFinset.mp (by rw [e]; exact Finset.mem_range.mpr hv)⟩

end Matching

theorem Perfect.size (h : Perfect G M) : 2*M.length = G.n :=
  h.toMatching.perfect_iff.mp h

end GM
