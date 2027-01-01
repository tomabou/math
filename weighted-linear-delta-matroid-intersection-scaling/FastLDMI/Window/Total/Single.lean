import FastLDMI.Window.Bound.Account

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} 

namespace Total
open Port
variable {m₀ : V → V} {d₀ U₀ J : Finset V}

/-! # A touched singleton would produce a tight exchange -/

def Touches (B : Matrix V V K) (J U₀ : Finset V) (i : V) :=
  KernelTest (extend B) (J.disjSum U₀) (source V K) ((extend B) (inl i))

namespace Touches
variable (a : Touches B J U₀ i)
include a

theorem chosen : ∃ j, U₀ = {j} := by
  have u : U₀.Nonempty := by
    by_contra h
    have b : U₀ = ∅ := not_nonempty_iff_eq_empty.mp h
    apply (one_ne_zero (α := K))
    refine (a 0 1 0 (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _) ?_).2.1
    rintro (k|k) m
    · simp [source]
    simp [b] at m
  obtain ⟨j,v⟩ := u
  refine ⟨j,eq_singleton_iff_unique_mem.mpr ⟨v,?_⟩⟩
  intro k m
  let z := unitVec K (inr k : H V) - unitVec K (inr j : H V)
  have e : z = 0 := by
    refine (a z 0 0 ?_ ?_ ?_ ?_).1
    · rintro (h|h) n
      · simp [z]
      have y : h ≠ k := fun p => n (inr_mem_disjSum.mpr (p.symm ▸ m))
      have w : h ≠ j := fun p => n (inr_mem_disjSum.mpr (p.symm ▸ v))
      simp [z,y,w]
    · unfold z;rw [dotProduct_sub,dot_unit,dot_unit];exact sub_self _
    · unfold z;rw [dotProduct_sub,dot_unit,dot_unit];exact sub_self _
    intro h _
    have x : pos z = 0 := by ext; simp [z,pos]
    rw [extend_mv,x,mulVec_zero,zero_smul,zero_smul,add_zero]
    cases h <;> rfl
  by_contra n
  have y := congrFun e (inr k)
  simp [z,n] at y

theorem reg (w : Alt B) : Reg B (insert i J) := by
  intro y m k
  let x := y - y i • unitVec K i
  let z : H V → K := Sum.elim x 0
  have f (j : V) : (B *ᵥ x) j = (B *ᵥ y) j - y i * B j i := by
    change B j ⬝ᵥ x = B j ⬝ᵥ y - _
    rw [show x = _ from rfl,dotProduct_sub,dotProduct_smul,dot_unit];rfl
  have r : Supp (J.disjSum U₀) z := by
    rintro (j|j) n
    · change x j = 0
      by_cases e : j = i
      · subst j;simp [x]
      have v : j ∉ J := fun h => n (inl_mem_disjSum.mpr h)
      simp [x,e,m.1 j (by simp [e,v])]
    rfl
  have t : source V K ⬝ᵥ z = 0 := by
    rw [source_dot];exact sum_eq_zero fun _ _ => rfl
  have y₀ : (extend B) (inl i) ⬝ᵥ z = 0 := by
    change (extend B *ᵥ z) (inl i) = 0
    rw [extend_mv];change (B *ᵥ x) i = 0
    rw [f,w.diag,show (B *ᵥ y) i = 0 from m.2 _ (mem_insert_self ..)];ring
  have b := a z 0 (y i) r t y₀
  have h : z = 0 ∧ (0:K) = 0 ∧ y i = 0 := by
    apply b
    rintro (j|j) n
    · rw [extend_mv,zero_smul,zero_add]
      change (B *ᵥ x) j = y i * B i j
      rw [f,w.skew j i,show (B *ᵥ y) j = 0 from m.2 _ (mem_insert_of_mem (inl_mem_disjSum.mp n))];ring
    rw [extend_mv,zero_smul,zero_add]
    change (0:K) = y i * 0
    rw [mul_zero]
  have e : x k = 0 := congrFun h.1 (inl k)
  simpa [x,h.2.2] using e

end Touches

end Total

end
end FastLDMI.Gliding
