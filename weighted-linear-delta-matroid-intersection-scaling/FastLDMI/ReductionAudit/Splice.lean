import FastLDMI.ReductionAudit.Stages
import FastLDMI.Audit.Whole.Splice

/-! # Substitution into the code splices without changing the tape -/

namespace FastLDMI.ReductionAudit
open LDMI
set_option synthInstance.maxSize 2200
set_option maxHeartbeats 450000

variable {K A B C D I : Type} {o : Ops K ℚ} {L : ℕ}

open Whole
variable {E X S : Type} {m : ℕ} {P : Scaling.Routines X S m}
variable {f : A → E × B} {g : E × C → D}
  {p : Code o f} {q : Code o g} {core sub : Route P B C}

/-- Execute the same splice with the additional checks at atomic
operations. Both invocations consume the data produced by earlier steps. -/
def checked (L : ℕ) (p : Code o f) (q : Code o g) (r : Route P B C) : Route P A D :=
  fun x y l => ∃ a z i b, Annotated L p x a ∧ r a.value.2 z i ∧
    Annotated L q (a.value.1,z) b ∧ y = b.value ∧ l = Whole.join a.trace i b.trace

theorem checked_iff {x : A} {y : D} {l : Tape P}
    (a : Safe L p x) (b : ∀ z, Safe L q ((f x).1,z))
    (c : ∀ z i, core (f x).2 z i ↔ sub (f x).2 z i) :
    checked L p q core x y l ↔ Whole.splice p q sub x y l := by
  constructor
  · rintro ⟨u,z,i,v,e,r,t,hy,hl⟩
    have h := erase e
    refine ⟨u,z,i,v,h,?_,erase t,hy,hl⟩
    rw [value h] at r ⊢
    exact (c z i).mp r
  · rintro ⟨u,z,i,v,e,r,t,hy,hl⟩
    refine ⟨u,z,i,v,a e,?_,?_,hy,hl⟩
    · rw [value e] at r ⊢
      exact (c z i).mpr r
    · rw [value e] at t ⊢
      exact b z t

end FastLDMI.ReductionAudit
