import FastLDMI.TS2.Compress.Row

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Compress

open Port
open Star (unitVec target)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {f y x b : V → K} {p r h i j : V}
    {t d J R : Finset V} {s : Slots V} {w : V → ℕ}

theorem Rebuild.alone (g : Rebuild B t f p R b) (a : Alt B) (l : p ∉ t)
    (n : ∀ r ∈ R, b r ≠ 0 → ¬KernelTest B (insert r t) f y) :
    KernelTest B (insert p t) f y ↔ Wide B t f ∧ drift p R b y ≠ 0 := by
  let A := probes B f y
  have α : Alt A := altProbe a _ _
  have key {z : Bool ⊕ V → K} (u : Hole A (Halo t) z) :
      mv A z (inr p) ≠ 0 ↔ Wide B t f ∧ drift p R b y ≠ 0 := by
    have no : ∑ i ∈ R, b i * mv A z (inr i) = 0 := by
      apply sum_eq_zero
      intro i m
      by_cases d : b i = 0
      · rw [d,zero_mul]
      have h : mv A z (inr i) = 0 :=
        by_contra fun k => n i m d (kernel_iff.mpr ((u.reg_insert α _).mpr k))
      rw [h,mul_zero]
    rw [wide_iff y,show Reg A ((univ.disjSum t).erase (inl true)) ↔ z (inl true) ≠ 0
      from u.reg_erase α (by simp [Halo]),g.residual u.null.1,no,zero_sub,neg_ne_zero,
      mul_ne_zero_iff,and_comm]
  rw [kernel_iff]
  constructor
  · intro r
    obtain ⟨z,u,e⟩ := r.hole α (mem_insert_self ..)
    rw [erase_insert (show inr p ∉ Halo t by simpa [Halo] using l)] at u
    exact (key u).mp (by rw [e]; exact one_ne_zero)
  · intro i
    obtain ⟨z,u,_⟩ := ((wide_iff y).mp i.1).fill α (by simp)
    exact (u.reg_insert α _).mpr ((key u).mpr i)

theorem unit_iff (a : Alt B) (l : p ∉ t) :
    KernelTest B (insert p t) f (unitVec K p) ↔ Wide B t f := by
  let y := unitVec K p
  let A := probes B f y
  have α : Alt A := altProbe a _ _
  let u := unitVec K (inl true : Bool ⊕ V)
  have n : Null A (Halo t) u := by
    constructor
    · intro j m
      simp [u,show j ≠ inl true from fun e => m (by simp [e,Halo])]
    · rintro (i|i) m
      · change A _ ⬝ᵥ u = _
        rw [Star.dot_unit];rfl
      · change A _ ⬝ᵥ u = _
        rw [Star.dot_unit]
        simp [A,y,probes,target,show i ≠ p from fun e => l (e ▸ inr_mem_disjSum.mp m)]
  have key {z : Bool ⊕ V → K} (v : Hole A (Halo t) z) :
      mv A z (inr p) ≠ 0 ∧ z (inl true) ≠ 0 := by
    obtain ⟨c,h⟩ := v.line u n
    constructor
    · have h' : mv A u (inr p) = c * mv A z (inr p) := by
        simp only [mv,mul_sum]
        exact sum_congr rfl fun i _ => by rw [h i,mul_left_comm]
      have t' : mv A u (inr p) ≠ 0 := by
        change A _ ⬝ᵥ u ≠ _
        rw [Star.dot_unit]
        simp [A,y,probes,target]
      exact (mul_ne_zero_iff.mp (h' ▸ t')).2
    · intro e
      simpa [u,e] using h (inl true)
  rw [kernel_iff,wide_iff y]
  constructor
  · intro r
    obtain ⟨z,v,_⟩ := r.hole α (mem_insert_self ..)
    rw [erase_insert (show inr p ∉ Halo t by simpa [Halo] using l)] at v
    exact (v.reg_erase α (by simp [Halo])).mpr (key v).2
  · intro r
    obtain ⟨z,v,_⟩ := r.fill α (by simp)
    exact (v.reg_insert α _).mpr (key v).1

end Compress

end
end FastLDMI.TS2
