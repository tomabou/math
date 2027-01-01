import FastLDMI.Tier.Batch.Result
import FastLDMI.Material.Pending

/-!
# Insertion of a local packet on a larger grid

The linear block acts by the identity outside the selected axes.
Both turns and the alternating contact are supported on those axes.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Emit
open Polar Arbor Polar.Frontier Batch
noncomputable section

variable {U V K : Type} [Field K] [DecidableEq U] [DecidableEq V]
    {C : V → Prop} {e : U → V} {F : Packet V K} {B : Packet U K} {q : V → ℤ}
    {i j : V}

structure Region (C : V → Prop) (e : U → V) (F : Packet V K) (B : Packet U K) : Prop where
  span : Span C e
  initial : e B.initial = F.initial
  hub : e B.hub = F.hub
  linear : F.linear.submatrix e e = B.linear
  skew : F.skew.submatrix e e = B.skew
  fixed : ∀ i j, ¬(C i ∧ C j) → F.linear i j = (1 : Matrix V V K) i j
  zero : ∀ i j, ¬(C i ∧ C j) → F.skew i j = 0

namespace Region
variable (a : Region C e F B)
include a

omit [DecidableEq U] in
theorem from_linear (i j : U) : F.linear (e i) (e j) = B.linear i j :=
  congrFun (congrFun a.linear i) j

omit [DecidableEq U] in
theorem from_skew (i j : U) : F.skew (e i) (e j) = B.skew i j :=
  congrFun (congrFun a.skew i) j

theorem source (q : V → ℤ) (i : U) : F.source q (e i) = B.source (q ∘ e) i := by
  simp [Packet.source,flipPrice,← a.initial,a.span.inj.eq_iff]

omit [DecidableEq U] in
theorem border : Borderless C F.linear := by
  intro i j n
  by_cases t : C i ∧ C j
  · exact iff_of_true t.1 t.2
  rw [a.fixed _ _ t,one_apply] at n
  by_cases r : i = j
  · rw [r]
  exact (n (if_neg r)).elim

variable [Fintype V] [Fintype U]

omit [DecidableEq U] in
theorem local_vec (v : V → K) (i : U) :
    (F.linear *ᵥ v) (e i) = (B.linear *ᵥ (v ∘ e)) i := by
  change (∑ j, F.linear (e i) j * v j) = _
  rw [← a.span.sum (fun j => F.linear (e i) j * v j) (by
    intro j t
    change F.linear (e i) j * v j = 0
    rw [show F.linear (e i) j = 0 by
      by_contra n
      exact t ((a.border n).mp (a.span.mem _)),zero_mul])]
  simp only [a.from_linear,Matrix.mulVec,dotProduct,Function.comp_apply]

omit [Fintype U] [DecidableEq U] in
theorem outer_vec (v : V → K) (p : ¬C i) : (F.linear *ᵥ v) i = v i := by
  have h : F.linear i = (1 : Matrix V V K) i :=
    funext fun j => a.fixed i j (fun c => p c.1)
  calc
    _ = ((1 : Matrix V V K) *ᵥ v) i := congrArg (fun w => w ⬝ᵥ v) h
    _ = _ := by rw [one_mulVec]

theorem unit (u : IsUnit B.linear.det) : IsUnit F.linear.det := by
  rw [Polar.unit_iff] at u ⊢
  intro v s
  have t : v ∘ e = 0 := u _ (funext fun i => by rw [← a.local_vec,s]; rfl)
  ext i
  by_cases p : C i
  · obtain ⟨j,rfl⟩ := a.span.fill _ p
    exact congrFun t j
  rw [← a.outer_vec v p,s]

theorem basis (u : Compatible (B.source (q ∘ e)) (B.source (q ∘ e)) B.linear) :
    Compatible (F.source q) (F.source q) F.linear := by
  refine ⟨a.unit u.unit,?_,rfl⟩
  intro i j n
  by_cases t : C i
  · obtain ⟨i,rfl⟩ := a.span.fill _ t
    obtain ⟨j,rfl⟩ := a.span.fill _ ((a.border n).mp t)
    rw [a.source,a.source]
    rw [a.from_linear] at n
    exact u.filt n
  rw [a.fixed _ _ (fun x => t x.1),one_apply] at n
  by_cases r : i = j
  · rw [r]
  exact (n (if_neg r)).elim

omit [Fintype V] [Fintype U] [DecidableEq U] in
theorem alt (u : Alt B.skew) : Alt F.skew := by
  constructor
  · intro i
    by_cases t : C i
    · obtain ⟨j,rfl⟩ := a.span.fill _ t
      rw [a.from_skew,u.diag]
    exact a.zero _ _ (fun v => t v.1)
  intro i j
  by_cases t : C i ∧ C j
  · obtain ⟨i,rfl⟩ := a.span.fill _ t.1
    obtain ⟨j,rfl⟩ := a.span.fill _ t.2
    rw [a.from_skew,a.from_skew,u.skew]
  rw [a.zero _ _ t,a.zero j i (fun p => t p.symm),neg_zero]

omit [Fintype U] [Fintype V] in
theorem strict (u : Strict (B.source (q ∘ e)) B.skew) : Strict (F.source q) F.skew := by
  intro i j n
  have t : C i ∧ C j := by by_contra k; exact n (a.zero _ _ k)
  obtain ⟨i,rfl⟩ := a.span.fill _ t.1
  obtain ⟨j,rfl⟩ := a.span.fill _ t.2
  rw [a.source,a.source]
  rw [a.from_skew] at n
  exact u n

theorem valid (u : B.Valid (q ∘ e)) : F.Valid q :=
  ⟨a.basis u.basis,a.alt u.alt,a.strict u.strict⟩

end Region
end
end FastLDMI.Tier.Emit
