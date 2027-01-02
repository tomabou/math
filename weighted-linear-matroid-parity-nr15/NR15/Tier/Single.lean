import NR15.Tier.Slice

/-! A leaf has exactly one active coordinate after static elimination. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Stream
open NR53 NR53.Skew Matrix Finset
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]

theorem Query.one {A : Matrix I I F} {s : Finset I} (q : Query A s)
    (a : Alt A) (n : s.card ≤ 1) :
    Line F (padded A s) (fun i => if i ∈ s then 1 else 0) := by
  obtain ⟨x,h⟩ := q
  obtain ⟨i,t⟩ := Function.ne_iff.mp h.ne
  have e : i ∈ s := by_contra (fun b => t (h.kill.1 _ b))
  have same (j : I) (m : j ∈ s) : j = i := card_le_one.mp n j m i e
  have eq : s = {i} := by
    ext j
    rw [mem_singleton]
    exact ⟨same _,fun h => h.symm ▸ e⟩
  subst s
  constructor
  · exact fun n => (show (1:F) ≠ 0 from one_ne_zero) (by simpa using congrFun n i)
  · constructor
    · intro j m
      exact ite_eq_right m
    · intro j w
      have k : j = i := mem_singleton.mp w
      subst j
      change ∑ z, A i z * (if z ∈ ({i} : Finset I) then 1 else 0) = 0
      simp [a.diagonal i]
  · intro y hy
    refine ⟨y i,?_⟩
    ext j
    by_cases b : j = i
    · simp [b]
    · have c : j ∉ ({i} : Finset I) := by simpa using b
      simp [b,hy.1 j c]

def applyGrid (n t : ℕ) (H Z : Grid F) := wide ((n,n),H,Z) (n+t)

theorem apply_at (n t : ℕ) (H Z : Grid F) {i : ℕ} (hi : i < t) :
    (fun j : Fin n => applyGrid n t H Z j.val i) =
      block n n H *ᵥ fun j : Fin n => Z j.val i := by
  ext j
  have b : i < n+t := hi.trans_le (Nat.le_add_left _ _)
  exact rectangle_in (dot H Z n) j.isLt b

def oneGrid (F : Type) [Field F] (n : ℕ) (L : Grid Bool) (p : Mem Bool) :=
  rectangle n 1 (fun j _ => if L 0 j && !p j then (1:F) else 0)

namespace Board
variable [DecidableEq F] (x : Board F)

def single := applyGrid x.n 1 x.lifted (oneGrid F x.n x.label x.selection)

variable {x}

theorem Valid.single_correct (h : x.Valid) (one : x.t = 1) : x.Correct x.single := by
  intro i hi
  have u : i = 0 := by have := hi.1; omega
  subst i
  have e : x.core = x.set 0 := by
    apply Subset.antisymm (x.core_subset hi)
    intro r hr
    apply (x.core_iff r).mpr
    refine ⟨x.set_subset hi hr,fun j hj => ?_⟩
    have t : j = 0 := by have := hj.1; omega
    exact t.symm ▸ hr
  have p := h.piv
  rw [e] at p
  have a := p.width Subset.rfl (h.query _ hi)
  simp at a
  have line := (p.query Subset.rfl (h.query _ hi)).one p.residual_alt a
  have b := (p.kernel Subset.rfl).symm.line line
  rw [Board.single,apply_at _ _ _ _ Nat.zero_lt_one,h.lift]
  have t : (fun j : Fin x.n => oneGrid F x.n x.label x.selection j.val 0) =
      (fun j : Fin x.n => if j ∈ x.set 0 \ x.picked then (1:F) else 0) := by
    ext j
    simp [oneGrid,set,picked]
  rw [t]
  exact b

end Board
end NR15.Tier.Stream
