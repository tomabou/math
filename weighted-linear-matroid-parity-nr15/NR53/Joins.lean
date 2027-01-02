import NR53.Pieces

/-! P.8.1. An orientation of the parts before a time interval.
The three levels 0, 1, 2 mean dormant, pivot falling and pivot rising.
A part of size s has credit 6s-2, 6s-3 or 1, respectively. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Stages
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

section

structure Stage (I : Type) where
  pin : I → I
  level : I → ℕ
  fixed : ∀ i, pin (pin i) = pin i
  common : ∀ i, level (pin i) = level i
  max : ∀ i, level i ≤ 2

namespace Stage
variable (a : Stage I) {i j : I}

def owing (i : I) : ℕ :=
  if a.level i = 2 then (if a.pin i = i then 1 else 0)
  else if a.pin i = i then 4 - a.level i else 6

def credit := ∑ i, a.owing i
def part (k : I) := piece a.pin k univ

@[simp] theorem member {i j : I} : i ∈ a.part j ↔ a.pin i = j := by simp [part]
@[simp] theorem origin (i : I) : i ∈ a.part (a.pin i) := (a.member).mpr rfl
@[simp] theorem center (i : I) : a.pin i ∈ a.part (a.pin i) := (a.member).mpr (a.fixed i)

theorem on_part (h : i ∈ a.part j) : a.level j = a.level i := by
  rw [← a.member.mp h,a.common]

omit [Fintype I] in
theorem present (i : I) (h : a.pin i = i) : 0 < a.owing i := by
  have := a.max i
  rw [owing]
  split_ifs <;> omega

theorem bound : a.credit ≤ 6 * Fintype.card I := by
  have h (i) (_ : i ∈ univ) : a.owing i ≤ 6 := by
    unfold owing; split_ifs <;> omega
  simpa [credit,mul_comm] using sum_le_sum h

theorem summed (f : I → ℕ) :
    ∑ k ∈ univ.filter (fun k => a.pin k = k), ∑ i ∈ a.part k, f i = ∑ i, f i := by
  rw [← sum_piece a.pin univ f]
  refine sum_subset (filter_subset _ _) ?_
  intro k hk w
  refine sum_eq_zero fun i h => ?_
  exact (w (mem_filter.mpr ⟨hk,by rw [← (mem_piece.mp h).2,a.fixed]⟩)).elim

end Stage

end

/-! Linear credit for opening old branches. A released branch
is shortened at level one, and exposes at least two children.
They can start at level zero independently. -/
namespace Stage

section
variable {a b c : Stage I}

def Same (a b : Stage I) (i : I) := a.pin i = b.pin i ∧ a.level i = b.level i

theorem account (a : Stage I) (h : ∀ k, a.pin k = k →
    let s := a.part k
    (∑ i ∈ s, b.owing i) ≤ ∑ i ∈ s, c.owing i ∧
    ((∑ i ∈ s, b.owing i) = ∑ i ∈ s, c.owing i → ∀ i ∈ s, b.Same c i)) :
    b.credit ≤ c.credit ∧ (b.credit = c.credit → ∀ i, b.Same c i) := by
  let U := univ.filter (fun k => a.pin k = k)
  have eq (q : Stage I) : q.credit = ∑ k ∈ U, ∑ i ∈ a.part k, q.owing i :=
    (a.summed q.owing).symm
  have le (k) (v : k ∈ U) := (h k (mem_filter.mp v).2).1
  rw [eq,eq c]
  refine ⟨sum_le_sum le,?_⟩
  intro e i
  refine (h _ (a.fixed i)).2 (le_antisymm (le _ ?_) ?_) i (a.origin i)
  · exact mem_filter.mpr ⟨mem_univ _,a.fixed i⟩
  · by_contra! r
    exact (ne_of_lt (sum_lt_sum le ⟨_,mem_filter.mpr ⟨mem_univ _,a.fixed i⟩,r⟩)) e

structure Opens (a b : Stage I) : Prop where
  condition : ∀ k, a.pin k = k →
    (∀ i ∈ a.part k, b.Same a i) ∨
      (a.level k = 1 ∧ ∃ u ∈ a.part k, ∃ v ∈ a.part k, u ≠ v ∧ b.pin u = u ∧ b.pin v = v)

theorem Opens.pay (o : a.Opens b) :
    b.credit ≤ a.credit ∧ (b.credit = a.credit → ∀ i, b.Same a i) := by
  apply account a
  intro k hk
  have hk' : k ∈ a.part k := (a.member).mpr hk
  rcases o.condition k hk with s|⟨l,u,y,v,z,t,q,r⟩
  · exact ⟨sum_le_sum (fun i h => le_of_eq (by rw [owing,(s i h).1,(s i h).2]; rfl)),
      fun _ => s⟩
  have old (i) (m : i ∈ a.part k) : a.owing i + (if i = k then 3 else 0) = 6 := by
    have e := a.member.mp m
    rw [owing,← a.on_part m,l,e]
    split_ifs <;> grind
  have moved (i) (_ : i ∈ a.part k) : b.owing i + (if i = u then 2 else 0) +
      (if i = v then 2 else 0) ≤ 6 := by
    rw [owing]
    split_ifs <;> grind
  have d := sum_congr rfl old
  have m := sum_le_sum moved
  simp only [sum_add_distrib,sum_ite_eq',ite_eq_left hk',ite_eq_left y,ite_eq_left z,
    sum_const,smul_eq_mul] at d m
  exact ⟨by omega,fun eq => by omega⟩

end

/-! Grouping and the change of direction. A hot part can remain
a singleton only with its previous pin. -/
section
variable {a b : Stage I}

structure Joins (a b : Stage I) : Prop where
  coarser : ∀ i, b.pin (a.pin i) = b.pin i
  locked : ∀ i, b.level i < 2 → b.pin i = a.pin i ∧ a.level i ≤ b.level i
  reuse : ∀ k, b.pin k = k → a.level k = 2 →
    (∀ i ∈ b.part k, a.pin i = a.pin k) → a.pin k = k

omit [Fintype I] in
theorem lower {i : I} (e : b.pin i = a.pin i) (h : a.level i ≤ b.level i)
    (w : b.level i < 2) : b.owing i ≤ a.owing i := by
  rw [owing,owing,e]
  split_ifs <;> omega

theorem Joins.per_part (h : a.Joins b) (k : I) (hk : b.pin k = k) :
    (∑ i ∈ b.part k, b.owing i) ≤ ∑ i ∈ b.part k, a.owing i ∧
    ((∑ i ∈ b.part k, b.owing i) = ∑ i ∈ b.part k, a.owing i → ∀ i ∈ b.part k, b.Same a i) := by
  have m : k ∈ b.part k := b.member.mpr hk
  by_cases t : b.level k < 2
  · have l (i) (v : i ∈ b.part k) : b.level i < 2 := (b.on_part v) ▸ t
    have s (i) (v : i ∈ b.part k) :=
      lower (h.locked i (l i v)).1 (h.locked i (l i v)).2 (l i v)
    refine ⟨sum_le_sum s,fun e i v => ⟨(h.locked i (l i v)).1,?_⟩⟩
    have p := (h.locked k t).1.symm.trans hk
    have q : a.level k = b.level k := by
      have u := (h.locked k t).2
      by_contra w
      have z : b.owing k < a.owing k := by
        simp only [owing,hk,p,↓reduceIte]; split_ifs <;> grind
      exact (ne_of_lt (sum_lt_sum s ⟨k,m,z⟩)) e
    rw [← b.on_part v,← q,← a.common i,← (h.locked i (l i v)).1,b.member.mp v]
  · have w := b.max k
    have y (i) (v : i ∈ b.part k) : b.owing i = if i = k then 1 else 0 := by
      rw [owing,← b.on_part v,b.member.mp v]
      split_ifs <;> grind
    have eq : ∑ i ∈ b.part k, b.owing i = 1 := by
      rw [sum_congr rfl y,sum_ite_eq',ite_eq_left m]
    have c (i) (v : i ∈ b.part k) : a.pin i ∈ b.part k :=
      b.member.mpr ((h.coarser i).trans (b.member.mp v))
    have p (i) := a.present _ (a.fixed i)
    have d := single_le_sum (f := a.owing) (fun _ _ => Nat.zero_le _) (c k m)
    rw [eq]
    refine ⟨(p k).trans_le d,?_⟩
    intro u
    have g : a.level k = 2 := by
      rw [owing,a.fixed,a.common] at d
      have := a.max k
      split_ifs at d <;> omega
    have all (i) (v : i ∈ b.part k) : a.pin i = a.pin k := by
      by_contra l
      have r : {a.pin i,a.pin k} ⊆ b.part k := insert_subset (c i v) (singleton_subset_iff.mpr (c k m))
      have j := sum_le_sum_of_subset_of_nonneg (f := a.owing) r (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair l] at j
      have := p i
      have := p k
      omega
    have keep := h.reuse _ hk g all
    intro i v
    exact ⟨(b.member.mp v).trans ((all i v).trans keep).symm,by
      rw [← b.on_part v,← a.common i,all i v,keep,g]; omega⟩

theorem Joins.pay (h : a.Joins b) :
    b.credit ≤ a.credit ∧ (b.credit = a.credit → ∀ i, b.Same a i) :=
  account b h.per_part

end

end Stage

end NR53.Stages
