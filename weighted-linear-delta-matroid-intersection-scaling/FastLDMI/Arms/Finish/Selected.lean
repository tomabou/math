import FastLDMI.Blocking.AxisPivot
import FastLDMI.Arms.Dag.Publish
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : LDMI.Mat V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Ordinary capped principal rank search

An output is inclusion-maximal when the cap has not been reached.
All set operations in this file are on proof witnesses. Their concrete
mask operations are supplied by the search loop.
-/

structure Selected (A : LDMI.Mat V K) (N : Finset V) (G : ℕ) (s : Finset V) (k : ℕ) : Prop where
  subset : s ⊆ N
  regular : Reg A s
  size : s.card = 2*k
  cap : k ≤ G
  maximal : k < G → ∀ u ⊆ N, s ⊆ u → Reg A u → u = s

namespace Selected
omit [DecidableEq K]

omit [DecidableEq V] in
theorem zero (A : LDMI.Mat V K) (N : Finset V) : Selected A N 0 ∅ 0 :=
  ⟨empty_subset _,reg_empty _,rfl,le_rfl,by simp⟩

omit [DecidableEq V] in
theorem empty (A : LDMI.Mat V K) (G : ℕ) : Selected A ∅ G ∅ 0 :=
  ⟨Subset.rfl,reg_empty _,rfl,Nat.zero_le _,fun _ _ h _ _ => Subset.antisymm h (empty_subset _)⟩

theorem skip (p : Selected A s G t k) (a : Alt A) (q : ∀ y ∈ s, A x y = 0) :
    Selected A (insert x s) G t k := by
  refine ⟨p.subset.trans (subset_insert _ _),p.regular,p.size,p.cap,?_⟩
  intro y u b e h
  have n : x ∉ u := by
    intro z
    have v : Null A u (basis x) := by
      constructor
      · intro j w
        have g : j ≠ x := fun f => w (f.symm ▸ z)
        simp [basis,g]
      intro j w
      rw [mv_basis]
      rcases mem_insert.mp (b w) with rfl|f
      · exact a.diag _
      rw [a.skew,q j f,neg_zero]
    have w := h _ v x
    simp [basis] at w
  exact p.maximal y u (fun j w => (mem_insert.mp (b w)).resolve_left
    (fun g => n (g ▸ w))) e h

theorem pair (a : Alt A) (e : Edge A x y) (p : Selected (LDMI.pivot A x y) s G t k)
    (l : x ∉ s) (r : y ∉ s) :
    Selected A (insert x (insert y s)) (G+1) (insert x (insert y t)) (k+1) := by
  have v := pivot_correct a e
  have z := a.pivot x y
  have d := a.ne e
  have cross {u : Finset V} (b : u ⊆ s) :
      ({x,y} : Finset V) ∆ u = insert x (insert y u) := by
    rw [xor_union]
    · ext i;simp
    exact disjoint_left.mpr (fun i w c => by
      rcases mem_insert.mp w with rfl|g
      · exact l (b c)
      exact r (mem_singleton.mp g ▸ b c))
  refine ⟨insert_subset_insert x (insert_subset_insert y p.subset),?_,?_,Nat.succ_le_succ p.cap,?_⟩
  · rw [← cross p.subset]
    exact (v.reg a z _).mp p.regular
  · have i : x ∉ t := fun g => l (p.subset g)
    have j : y ∉ t := fun g => r (p.subset g)
    rw [card_insert_of_notMem (by simp [d,i]),card_insert_of_notMem j,p.size]
    omega
  intro m u b c h
  have x₀ : x ∈ u := c (by simp)
  have y₀ : y ∈ u := c (by simp)
  have t₀ : u ∩ s ⊆ s := inter_subset_right
  have w : t ⊆ u ∩ s :=
    fun i g => mem_inter.mpr ⟨c (by simp [g]),p.subset g⟩
  have j : insert x (insert y (u ∩ s)) = u := by
    ext i
    constructor
    · intro m
      rcases mem_insert.mp m with rfl|a
      · exact x₀
      rcases mem_insert.mp a with rfl|v
      · exact y₀
      exact (mem_inter.mp v).1
    intro z
    rcases mem_insert.mp (b z) with rfl|g
    · simp
    rcases mem_insert.mp g with rfl|t
    · simp
    simp [z,t]
  have g : Reg (LDMI.pivot A x y) (u ∩ s) :=
    (v.reg a z _).mpr (by rw [cross t₀,j];exact h)
  have k' := p.maximal (by omega) _ t₀ w g
  exact j.symm.trans (by rw [k'])

theorem step (a : Alt A) (e : Edge A x y) (r : y ∈ s) (d : x ∉ s)
    (p : Selected (LDMI.pivot A x y) (s.erase y) G t k) :
    Selected A (insert x s) (G+1) (insert x (insert y t)) (k+1) := by
  have q := pair a e p (fun w => d (mem_erase.mp w).2) (notMem_erase _ _)
  rwa [insert_erase r] at q

end Selected

end
end FastLDMI.Arms.Finish
