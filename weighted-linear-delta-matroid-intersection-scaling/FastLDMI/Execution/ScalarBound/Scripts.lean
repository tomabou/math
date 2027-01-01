import FastLDMI.Execution.ScalarBound.Blocks

/-! # Rules for transferring operand bounds through the driver syntax -/

namespace FastLDMI.Scaling.ScalarBound
open DigitSteps

variable {A B C X S : Type} {m n W b : Nat}
set_option maxHeartbeats 210000

variable {P : Routines X S m}

def Secure (b : Nat) {t : Task A B} (s : Script P t) (x : A) :=
  ∀ ⦃y l⦄, execute s x y l → guarded b l

namespace Secure

variable {t : Task A B} {p : Script P t} {x : A}

theorem code {f : A → B} {a : Code f} (h : Safe m b a x) :
    Secure (P:=P) b (.localOp a) x := by
  rintro _ _ ⟨_,rfl⟩
  exact guarded.localOps h

theorem first {a : Arg X m} (h : within b a) :
    Secure (P:=P) b .first a := by
  rintro _ _ ⟨_,_,rfl⟩
  exact guarded.one h

theorem next {a : Arg X m × S} (h : within b a.1) :
    Secure (P:=P) b .next a := by
  rintro _ _ ⟨_,_,rfl⟩
  exact guarded.one h

theorem save (h : Secure b p x) :
    Secure b (.save p) x := by
  rintro _ _ ⟨_,_,e,_,rfl⟩
  exact (h e).join (guarded.pair trivial trivial)

theorem seq {u : Task B C} {q : Script P u} (h : Secure b p x)
    (w : ∀ ⦃y r⦄, t x y r → Secure b q y) :
    Secure b (.seq p q) x := by
  rintro _ _ ⟨y,_,_,e,z,rfl⟩
  exact ((h e).join (guarded.one (z:=.unit .pass) trivial)).join
    (w ((script_iff p x y _).mpr ⟨_,e,rfl⟩) z)

end Secure

end FastLDMI.Scaling.ScalarBound

