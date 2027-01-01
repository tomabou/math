import FastLDMI.TS2.Border.Optimum
import FastLDMI.Arms.Fibers

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2.Transfer
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U G K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] [Fintype G] [DecidableEq G]
  {P : Input V K} {B L M A : Matrix V V K} {q : V → ℤ} {x : Bed V K}
  {X : Info V K} {h b i j : V} {r f : V → K} {t D : Finset V} {l : ℤ}
  {y : Store V K} {g : V → G} {heads : Heads g} {s : Shelf heads K}
open Star (unitVec unit_dot dot_unit)
variable {T : Matrix U V K} {J : Finset U}

structure Link (B : Matrix V V K) (h b : V) (r : V → K) : Prop where
  alt : Alt B
  diff : h ≠ b
  empty : B b = 0
  head : r h = 0
  tail : r b = 0

namespace Link
variable (e : Link B h b r)
include e

theorem open_alt : Alt (B + Gauge.spoke b r) := by
  constructor
  · intro i
    rw [add_apply,e.alt.diag,(Gauge.alternating ..).diag,zero_add]
  intro i j
  rw [add_apply,add_apply,e.alt.skew i j,(Gauge.alternating ..).skew i j,neg_add]

theorem far (i : V) : B i b = 0 := by rw [e.alt.skew,e.empty]; simp

theorem edge (v : V → K) (n : v b = 0) :
    (B + Gauge.spoke b r) h ⬝ᵥ v = v ⬝ᵥ B h := by
  rw [dotProduct_comm]
  apply sum_congr rfl
  intro i _
  by_cases p : i = b
  · rw [p,n,zero_mul,zero_mul]
  rw [add_apply,Gauge.apart _ e.diff p,add_zero]

theorem touch (v : V → K) : (B + Gauge.spoke b r) b ⬝ᵥ v = v ⬝ᵥ r := by
  have z : (B + Gauge.spoke b r) b = r := by
    ext i
    rw [add_apply,e.empty,Gauge.atHead _ _ _ e.tail]
    simp
  rw [z,dotProduct_comm]

omit e in
theorem block (v w : V → K) (n : v b = 0) (m : w b = 0) :
    v ⬝ᵥ (B + Gauge.spoke b r) *ᵥ w = v ⬝ᵥ B *ᵥ w := by
  apply sum_congr rfl
  intro i _
  by_cases p : i = b
  · rw [p,n,zero_mul,zero_mul]
  apply congrArg (v i * ·)
  apply sum_congr rfl
  intro j _
  by_cases q : j = b
  · rw [q,m,mul_zero,mul_zero]
  simp only [add_apply,Gauge.apart _ p q,add_zero]

end Link


end
end FastLDMI.TS2.Transfer
