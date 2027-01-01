import FastLDMI.Audit.Matoya.Erasure
import FastLDMI.Audit.Matoya.Deterministic
import FastLDMI.Audit.Matoya.Restore
import FastLDMI.Audit.Field.Affine

/-!
# The four selected programs

The static check covers the full tree, including unused branches.
With ordinary source execution and the operand bound supplied, each
signed instruction report exists and is unique.
-/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

variable [Field K] [DecidableEq K] {z : K → Bool} {D : Dimensions}
    {f : A → B} {p : Code (arithmetic K ℚ) f}
    {x : A} {r t : Report K B}

open ReductionAudit FieldCheck
open Reduction Reduction.Physical
set_option maxRecDepth 3200

structure Static (D : Dimensions) {f : A → B} (p : Code (arithmetic K ℚ) f) : Prop where
  plain : simple p.control = true
  sized : bounded D p

theorem Static.lift {L : ℕ} {u : Execution B} (s : Static D p) (e : ZeroOracle z)
    (a : Annotated L p x u) : ∃ r, Run D z p x r ∧ r.erase = u ∧ r.Fits L :=
  restore e s.plain s.sized a

theorem Static.exact {L : ℕ} {u : Execution B} (s : Static D p) (e : ZeroOracle z)
    (a : Safe L p x) :
    p.Exec x u ↔ ∃! r, Run D z p x r ∧ r.erase = u ∧ r.Fits L := by
  constructor
  · intro g
    obtain ⟨r,t,h,j⟩ := s.lift e (a g)
    exact ⟨r,⟨t,h,j⟩,fun _ k => k.1.unique t⟩
  · rintro ⟨_,⟨g,rfl,_⟩,_⟩
    exact g.erase e

theorem programs (e : ZeroOracle z) (n x y : ℕ) :
    let d := Dimensions.mk n x y
    let w := shape K n x y
    Static d (front K n x y) ∧ Static d w.prepare.code ∧
      Static d w.finish.code ∧ Static d (back K n x y) := by
  have h := integral e n x y
  simp only [tree] at h
  obtain ⟨a,b,c,f⟩ := h
  obtain ⟨r,s,t,u⟩ := affine K n x y
  exact ⟨⟨a,r⟩,⟨b,s⟩,⟨c,t⟩,⟨f,u⟩⟩

end FastLDMI.Audit.Matoya
