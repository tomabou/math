import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Sum

/-! Finite combinatorics used in F.1. A block label remembers membership
in every cut respected by a given system of edges. -/
set_option autoImplicit false

namespace NR53.Blocks
open Finset

section Filters
variable {ι K F : Type} [Fintype ι] [Fintype K] [DecidableEq K] [AddCommMonoid F]

/-- Group equal cut systems. Choose a nonvanishing group with as many cuts
as possible. Its upward sum, including all strictly finer groups, is nonzero. -/
theorem maximal_group (cuts : ι → Finset K) (w : ι → F) (h : ∑ i, w i ≠ 0) :
    ∃ i, (∑ j with cuts i ⊆ cuts j, w j) ≠ 0 := by
  classical
  let part := fun k : Finset K => ∑ i with cuts i = k, w i
  have tot : ∑ k, part k ≠ 0 := by
    rw [show ∑ k, part k = ∑ i, w i from sum_fiberwise univ cuts w]
    exact h
  obtain ⟨k,hk,hpos⟩ := exists_ne_zero_of_sum_ne_zero tot
  let s := univ.filter (fun k => part k ≠ 0)
  obtain ⟨a,ha,hmax⟩ := exists_max_image s card ⟨k,mem_filter.mpr ⟨hk,hpos⟩⟩
  have hn : part a ≠ 0 := (mem_filter.mp ha).2
  obtain ⟨i,hi,_⟩ := exists_ne_zero_of_sum_ne_zero hn
  refine ⟨i,?_⟩
  rw [(mem_filter.mp hi).2]
  let up := univ.filter (fun k => a ⊆ k)
  have he : ∑ k ∈ up, part k = ∑ j with a ⊆ cuts j, w j := by
    unfold part
    rw [sum_fiberwise_eq_sum_filter]
    simp [up]
  rw [← he,sum_eq_single a]
  · exact hn
  · intro b hb ne
    by_contra hbad
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      (show a ⊆ b ∧ a ≠ b from ⟨(mem_filter.mp hb).2,Ne.symm ne⟩))
    exact Nat.not_lt_of_ge (hmax b (mem_filter.mpr ⟨mem_univ _,hbad⟩)) lt
  · simp [up]

end Filters

section Graph
variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

abbrev Cut (V : Type) := V → Bool
abbrev Label (V : Type) := Finset (Cut V)

def cuts (u v : E → V) : Finset (Cut V) :=
  univ.filter (fun c => ∀ e, c (u e) = c (v e))

def tag (C : Finset (Cut V)) (x : V) : Label V := C.filter (fun c => c x)

omit [DecidableEq V] in
theorem tag_eq_iff {C : Finset (Cut V)} {x y : V} :
    tag C x = tag C y ↔ ∀ c ∈ C, c x = c y := by
  constructor
  · intro h c hc
    have he : c ∈ tag C x ↔ c ∈ tag C y := h ▸ Iff.rfl
    simp only [tag,mem_filter,hc,true_and] at he
    exact Bool.eq_iff_iff.mpr he
  · intro h
    ext c
    by_cases hc : c ∈ C
    · simp only [tag,mem_filter,h c hc]
    · simp [tag,hc]

theorem tag_edge (u v : E → V) (e : E) :
    tag (cuts u v) (u e) = tag (cuts u v) (v e) :=
  tag_eq_iff.mpr (fun _ hc => (mem_filter.mp hc).2 e)

def internal (u v : E → V) (s : Finset V) :=
  univ.filter (fun e => u e ∈ s ∧ v e ∈ s)

omit [Fintype V] in
private theorem grow_one (u v : E → V) (s : Finset V) (e : E) (x : V)
    (out : x ∉ s) (inside : u e ∈ insert x s ∧ v e ∈ insert x s)
    (new : ¬(u e ∈ s ∧ v e ∈ s)) (hc : s.card ≤ (internal u v s).card + 1) :
    (insert x s).card ≤ (internal u v (insert x s)).card + 1 := by
  have sub : internal u v s ⊂ internal u v (insert x s) := by
    constructor
    · intro i hi
      obtain ⟨_,a,b⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem a,mem_insert_of_mem b⟩
    · intro sub
      exact new (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _,inside⟩))).2
  rw [card_insert_of_notMem out]
  have := card_lt_card sub
  omega

/-- A connected fiber with k vertices needs at least k-1 edges. The
statement is valid for loops, parallel edges and the empty fiber. -/
theorem vertex_bound (u v : E → V) (q : Label V) :
    (univ.filter (fun x => tag (cuts u v) x = q)).card ≤
    (univ.filter (fun e => tag (cuts u v) (u e) = q)).card + 1 := by
  classical
  let C := cuts u v
  let T := univ.filter (fun x => tag C x = q)
  let ok := T.powerset.filter (fun s => s.card ≤ (internal u v s).card + 1)
  by_cases ht : T.Nonempty
  · obtain ⟨x,hx⟩ := ht
    have init : {x} ∈ ok := mem_filter.mpr
      ⟨mem_powerset.mpr (singleton_subset_iff.mpr hx),by simp⟩
    obtain ⟨s,hs,hm⟩ := exists_max_image ok card ⟨_,init⟩
    have hsT := mem_powerset.mp (mem_filter.mp hs).1
    have hcost := (mem_filter.mp hs).2
    have hsne : s.Nonempty := card_pos.mp (lt_of_lt_of_le (by simp) (hm _ init))
    have closed (e : E) : u e ∈ s ↔ v e ∈ s := by
      constructor
      · intro hu
        by_contra hv
        have hvT : v e ∈ T := mem_filter.mpr
          ⟨mem_univ _,(tag_edge u v e).symm.trans (mem_filter.mp (hsT hu)).2⟩
        have hb := grow_one u v s e (v e) hv
          ⟨mem_insert_of_mem hu,mem_insert_self _ _⟩ (fun h => hv h.2) hcost
        have le := hm (insert (v e) s)
          (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvT hsT),hb⟩)
        rw [card_insert_of_notMem hv] at le
        omega
      · intro hv
        by_contra hu
        have huT : u e ∈ T := mem_filter.mpr
          ⟨mem_univ _,(tag_edge u v e).trans (mem_filter.mp (hsT hv)).2⟩
        have hb := grow_one u v s e (u e) hu
          ⟨mem_insert_self _ _,mem_insert_of_mem hv⟩ (fun h => hu h.1) hcost
        have le := hm (insert (u e) s)
          (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset huT hsT),hb⟩)
        rw [card_insert_of_notMem hu] at le
        omega
    let c : Cut V := fun y => decide (y ∈ s)
    have hc : c ∈ C := mem_filter.mpr ⟨mem_univ _,fun e => by simp [c,closed e]⟩
    obtain ⟨a,ha⟩ := hsne
    have sub : T ⊆ s := by
      intro b hb
      have e : tag C a = tag C b :=
        (mem_filter.mp (hsT ha)).2.trans (mem_filter.mp hb).2.symm
      have := tag_eq_iff.mp e c hc
      simpa [c,ha] using this
    refine (card_le_card sub).trans (hcost.trans (Nat.add_le_add_right (card_le_card ?_) _))
    intro e he
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp (hsT (mem_filter.mp he).2.1)).2⟩
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp ht]
    simp

end Graph
end NR53.Blocks
