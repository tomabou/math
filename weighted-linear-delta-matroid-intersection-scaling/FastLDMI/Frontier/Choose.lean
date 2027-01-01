import FastLDMI.Frontier.Absorb

/-!
# Switching the current virtual hub

An empty virtual choice is represented by the same hub. All identities
below also cover that case.
-/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Polar.Frontier
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {S : Table V K} {A : Change V K} {P : Rep V K} {J : Finset V}
    {a b h : V} {L W B : Matrix V V K} {p q : V → ℤ} {l : ℤ}

theorem turn_pattern (K : Type) [Field K] (i b : V) :
    turn K (pattern i b) * turn K {b} = turn K {i} := by
  apply Matrix.ext_of_mulVec_single
  intro k
  rw [← mulVec_mulVec,turn_mv,turn_mv,turn_mv]
  ext j
  simp only [Function.comp_apply]
  congr 1
  rcases j with j|j <;> by_cases a : j = b <;> by_cases c : j = i <;>
    simp_all [changeAt,pattern,mem_symmDiff]

omit [Fintype V] in
theorem high_flip (q : V → ℤ) (i b : V) (l : ℤ) :
    flipPrice (high q b l) (pattern i b) = high q i l := by
  ext j
  by_cases a : j = b <;> by_cases c : j = i <;>
    simp_all [flipPrice,pattern,mem_symmDiff,high,grow] <;> omega

omit [Fintype V] in
theorem pattern_change (i j b : V) : pattern j b ∆ pattern i b = pattern j i := by
  ext k
  simp only [pattern,mem_symmDiff,mem_singleton]
  tauto

omit [Fintype V] in
theorem high_cost (q : V → ℤ) (i b : V) (l : ℤ) :
    cost (high q b l) (pattern i b) = q i - q b := by
  by_cases e : i = b
  · subst i
    simp [cost,pattern]
  have t : pattern i b = {i,b} := by
    ext k
    simp only [pattern,mem_symmDiff,mem_insert,mem_singleton]
    grind
  rw [t,cost,sum_insert (by simpa using e),sum_singleton,high_at,high_away _ _ e]
  omega

namespace Packet

def start (K : Type) [Field K] (a : V) : Packet V K := ⟨a,a,1,0⟩

theorem start_valid (K : Type) [Field K] (a : V) (p : V → ℤ) :
    (start K a).Valid p := by
  refine ⟨⟨by simp [start],Respects.one _,rfl⟩,?_,?_⟩
  · constructor <;> intros <;> simp [start]
  · intro i j n; exact (n rfl).elim

theorem start_apply (a : V) (S : Table V K) : (start K a).apply S = S := by
  have off : (start K a).offset S.q = 0 := by simp [offset,start,source,flipPrice]
  have priceEq : (start K a).target S.q = S.q := by
    ext i
    by_cases t : i = a <;> simp [target,source,start,flipPrice,t]
  have mapEq : (start K a).change = 1 := by simp [start,change,turn_twice]
  simp only [apply,off,sub_zero,priceEq,mapEq,Matrix.one_mul]

variable (B : Packet V K)

def choose (i : V) : Packet V K := {B with hub := i}

theorem choose_change (i : V) :
    (B.choose i).change = turn K (pattern i B.hub) * B.change := by
  simp only [change,choose,← Matrix.mul_assoc,turn_pattern]

omit [Fintype V] [Field K] in
theorem choose_price (i : V) (p : V → ℤ) (l : ℤ) :
    grow ((B.choose i).target p) i l =
      flipPrice (grow (B.target p) B.hub l) (pattern i B.hub) :=
  (high_flip (B.source p) i B.hub l).symm

omit [Fintype V] [Field K] in
theorem choose_offset (i : V) (p : V → ℤ) (l : ℤ) :
    (B.choose i).offset p = B.offset p +
      cost (grow (B.target p) B.hub l) (pattern i B.hub) := by
  rw [show grow (B.target p) B.hub l = high (B.source p) B.hub l from rfl,high_cost]
  simp only [choose,offset,source]
  omega

theorem Valid.choose {B : Packet V K} (v : B.Valid p) (i : V) : (B.choose i).Valid p :=
  ⟨v.basis,v.alt,v.strict⟩

end Packet
end
end FastLDMI.Polar.Frontier
