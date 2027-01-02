import NR53.ForestCost

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Tree
open NR53.Forest NR53.Phase
variable {m : ℕ} {t : TreeData} {k : Fin (count t+1)}

abbrev Jumps := Mem (ℕ × ℕ)
abbrev Bundle := Data × Mem ℕ

def load (m : ℕ) (t : TreeData) : Bundle := (data m t,Forest.parent m t)
def stride (b : Bundle) (x k : ℕ) : ℕ × ℕ :=
  if k < b.1.2.2.1 then
    let i := b.1.2.2.2 k
    if b.1.2.1.2.2.1 i x then (k,0) else (b.2 k,b.1.2.1.2.2.2 i)
  else (k,0)

def skip (z : Jumps) (k : ℕ) := ((z (z k).1).1,(z k).2+(z (z k).1).2)
def ladder (b : Bundle) (x : ℕ) : ℕ → Jumps :=
  scan (tab (0,0) (b.1.2.2.1+1) (stride b x))
    (fun _ z => tab (0,0) (b.1.2.2.1+1) (skip z))

def amount (m : ℕ) (t : TreeData) (x : Fin m) (k : Fin (count t+1)) : ℕ :=
  ∑ i : Fin t.1, if area m t k ⊆ (readTree m t).side i ∧ x ∉ (readTree m t).side i
    then (readTree m t).len i else 0

structure Layout (m : ℕ) (t : TreeData) where
  R : Regions (readTree m t) (count t+1)
  same : R.area = area m t
  child : R.child = Forest.child t
  top : R.root = Forest.root t

theorem Layout.edge_point (h : Layout m t) (k : Fin (count t+1)) (x : Fin m)
    (q : x ∉ area m t k) :
    ∃ i ∈ (readTree m t).live, h.R.child i = k ∧ k.val < count t ∧ (edges t).2 k.val = i.val := by
  have a : k ≠ h.R.root := by
    intro v
    rw [v,←h.same,h.R.top] at q
    exact q (mem_univ _)
  obtain ⟨i,w,r⟩ := h.R.source _ a
  refine ⟨i,w,r,?_⟩
  rw [h.child] at r
  rw [←r,actual m t i w]
  exact edge m t i w

theorem Layout.ascent (h : Layout m t) (x : Fin m) (k l : Fin (count t+1)) (i : Fin t.1)
    (z : i ∈ (readTree m t).live) (u : h.R.child i = k) (q : x ∉ area m t k)
    (a : h.R.area k ⊂ h.R.area l)
    (p : ∀ j, h.R.area k ⊂ h.R.area j → h.R.area l ⊆ h.R.area j) :
    amount m t x k = (readTree m t).len i + amount m t x l := by
  have r := h.R.below i z
  rw [u] at r
  rw [←h.same] at q
  unfold amount
  rw [←h.same,show (readTree m t).len i = ∑ j : Fin t.1, if j = i then (readTree m t).len j else 0 by simp,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases f : j = i
  · subst j
    simp only [←r,Finset.Subset.refl,q,not_false_eq_true,and_self,ite_true]
    rw [ite_eq_right (fun c => a.2 c.1),add_zero]
  rw [ite_eq_right f,zero_add]
  by_cases live : j ∈ (readTree m t).live
  · rw [← h.R.below _ live]
    have w : h.R.area k ⊆ h.R.area (h.R.child j) ↔ h.R.area l ⊆ h.R.area (h.R.child j) := by
      refine ⟨fun e => p _ (Finset.ssubset_iff_subset_ne.mpr ⟨e,?_⟩),fun e => a.1.trans e⟩
      intro t
      exact f (h.R.names live z ((h.R.inj t).symm.trans u.symm))
    simp only [w]
  have y := mt Prices.mem_live.mpr live
  simp [Nat.eq_zero_of_not_pos y]

theorem Layout.beginning (h : Layout m t) (x : Fin m) (k : Fin (count t+1)) :
    ∃ l : Fin (count t+1), l.val = (stride (load m t) x k).1 ∧
      amount m t x k = (stride (load m t) x k).2 + amount m t x l ∧
      (x ∈ area m t l ∨ (area m t k).card + 1 ≤ (area m t l).card) := by
  by_cases q : x ∈ area m t k
  · have g := (inside_iff m t k x).mpr q
    unfold inside at g
    have e : stride (load m t) x k = (k.val,0) := by
      unfold stride load data
      by_cases f : k.val < count t
      · simp only [ite_eq_left f] at g
        simp [Forest.count] at f
        simp [f,g]
      simp [Forest.count] at f
      simp [f]
    exact ⟨k,by rw [e],by rw [e,zero_add],Or.inl q⟩
  obtain ⟨i,z,r,b,e⟩ := h.edge_point _ x q
  have n : k ≠ h.R.root := by
    intro v; rw [v,h.top] at b; exact (lt_irrefl _) b
  obtain ⟨l,f,p⟩ := parent_spec h.R h.same k
  obtain ⟨a,u⟩ := p n
  have c := h.ascent x k l i z r q a u
  rw [h.same] at a
  have g := mt (inside_iff m t k x).mp q
  rw [inside,ite_eq_left b,e] at g
  unfold Forest.count at b
  simp only [stride,load,data,ite_eq_left b,e,ite_eq_right g]
  exact ⟨l,f,c,Or.inr (card_lt_card a)⟩

end Tree
end NR15.Root.High
