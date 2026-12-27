import WLMI.SetupHeight.Native
import WLMI.SetupHeight.GateRoll

/-! # Local control-flow laws shared by the direct and coordinate implementations -/
noncomputable section
namespace WLMI.ThreadBits
open History
open Twin (tree Link Value Instruction)
variable {K : Type} [Field K] [DecidableEq K]

structure Laws (C : Machine K) : Prop where
  run : ∀ {X Y : Type} {I : Link X X} {J : Link Y Y} {c : Model.Cmd K X Y},
    Twin.Program C.link I J c c → ∀ x, C.out (tree c) (I.repr x) = J.repr (c.run x).1
  numeric : ∀ {k o x}, ordinary o = true → charge o x ≤ 2^k → C.safe k (.atom o) x
  alarm : ∀ {k a x}, C.safe k a x → ∀ t, C.safe k (.alarm t a) x
  branch : ∀ {k a b c x}, C.safe k a x →
    ((C.out a x).flag = true → C.safe k b x) →
    ((C.out a x).flag = false → C.safe k c x) → C.safe k (.branch a b c) x
  option : ∀ {k a b c x}, C.safe k a x →
    ((C.out a x).maybe = none → C.safe k b x) →
    (∀ y, (C.out a x).maybe = some y → C.safe k c (.prod x y)) → C.safe k (.option a b c) x
  sum : ∀ {k a b c x}, C.safe k a x →
    (∀ y, (C.out a x).out = .inl y → C.safe k b (.prod x y)) →
    (∀ y, (C.out a x).out = .inr y → C.safe k c (.prod x y)) → C.safe k (.sum a b c) x

  repeatUntil : ∀ {k a b x n} (I : ℕ → V → Prop), C.safe k a x → I n (C.out a x) →
    (∀ i, i < n → ∀ y, I (i+1) y → C.safe k b (.prod x y) ∧
      ∀ z, (C.out b (.prod x y)).out = .inl z → I i z) → C.safe k (.repeatUntil n a b) x
  fold : ∀ {k a b x n} (I : ℕ → V → Prop), C.safe k a x → I n (C.out a x) →
    (∀ i, i < n → ∀ y, I (i+1) y → C.safe k b (.prod x (.prod (.nat i) y)) ∧
      I i (C.out b (.prod x (.prod (.nat i) y)))) → C.safe k (.fold n a b) x
  stream : ∀ {k a b x n} (I : ℕ → V → Prop), C.safe k a x → I n (C.out a x) →
    (∀ i, i < n → ∀ y, I (i+1) y → C.safe k b (.prod x y) ∧ I i (C.out b (.prod x y)).snd) →
    C.safe k (.stream n a b) x
  unwind : ∀ {k a b c x} (I : List V → V → Prop), C.safe k a x → C.safe k b x →
    I (C.out a x).items (C.out b x) →
    (∀ u us y, I (u::us) y → C.safe k c (.prod x (.prod u (.prod (.stack us) y))) ∧
      I us (C.out c (.prod x (.prod u (.prod (.stack us) y))))) → C.safe k (.unwind a b c) x

end WLMI.ThreadBits
