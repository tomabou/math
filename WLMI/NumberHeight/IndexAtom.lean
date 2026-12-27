import WLMI.NumberHeight.Tags

/-! # Elementary arithmetic for shape calculations -/
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
namespace WLMI.ThreadBits.Indexing
open History Height Design Design.Power Model
open Twin (Value Instruction tree Link)
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
  {N P R a b d h i j k l m n r u t : ℕ}
  {x y : V} {p q z : Twin.Tree}
set_option linter.unusedSectionVars false

def Basic (b : ℕ) : Instruction → Prop
  | .index _ i => i ≤ 2^b
  | .copy | .fst | .snd | .nil | .some | .emptyList | .read _ | .val _
  | .nzero | .oneNat | .nmul | .ndiv | .nadd | .nle | .nsub | .nmod
  | .neq | .inside _ | .kzero | .kone | .yes | .no | .feq _ | .fle _ => True
  | _ => False

def Well (b : ℕ) : Twin.Tree → Prop
  | .atom o => Basic b o
  | .seq p q | .pair p q => Well b p ∧ Well b q
  | .branch p q r | .option p q r => Well b p ∧ Well b q ∧ Well b r
  | .table n p => n ≤ 2^b ∧ Well b p
  | .fold n p q => n ≤ 2^b ∧ Well b p ∧ Well b q
  | _ => False

def depth : Twin.Tree → ℕ
  | .atom _ => 1
  | .seq p q | .pair p q => depth p + depth q
  | .branch p q r | .option p q r => depth p + depth q + depth r
  | .table _ p => depth p
  | .fold n p q => depth p + n * depth q
  | _ => 0

def rise (n b : ℕ) := 2^n * b

theorem rise_in (n b : ℕ) : b ≤ rise n b :=
  Nat.le_mul_of_pos_left b (Nat.two_pow_pos _)

theorem rise_add (n m b : ℕ) : rise (n+m) b = rise m (rise n b) := by
  unfold rise; rw [Nat.add_comm,Nat.pow_add,Nat.mul_assoc]

theorem rise_le (le : n ≤ m) (b : ℕ) : rise n b ≤ rise m b :=
  Nat.mul_le_mul_right b (Nat.pow_le_pow_right (by decide) le)

theorem rise_arg (n : ℕ) (le : b ≤ a) : rise n b ≤ rise n a :=
  Nat.mul_le_mul_left _ le

variable {o : Instruction}

theorem basic_safe (D : Numbers C) (ho : Basic i o) (hx : Clean b x) :
    C.safe (rise 1 b) (.atom o) x := by
  cases o with
  | nmul => exact D.laws.numeric rfl (min_le_of_left_le ((hx.mono (rise_in 1 b)).fst.number))
  | kmul | kinv | rtimes | rinv => exact False.elim ho
  | _ => exact C.free rfl

theorem basic_out (D : Numbers C) (ho : Basic i o) (he : 1 ≤ b) (hb : i ≤ b)
    (hx : Clean b x) : Clean (rise 1 b) (C.out (.atom o) x) := by
  have le : b ≤ rise 1 b := rise_in 1 b
  have k := hx.mono le
  have hv : rise 1 b = b+b := by unfold rise; rw [pow_one,two_mul]
  cases o <;> first | exact False.elim ho | rw [C.out_atom rfl] |
    (rw [C.zero]; exact D.field ..) | (rw [C.one]; exact D.field ..)
  case copy => exact k
  case fst => exact k.fst
  case snd => exact k.snd
  case nil => exact Clean.empty
  case some => exact k.full
  case emptyList => exact Clean.stack (by simp)
  case read => exact k.fst.read _
  case val => exact k
  case index => exact (Clean.nat ho).mono (hb.trans le)
  case inside =>
    rw [Instruction.apply]
    split
    · exact k.full
    · exact Clean.empty
  case nzero => exact Clean.nat (Nat.zero_le _)
  case oneNat => exact Clean.nat (Nat.two_pow_pos _)
  case nadd =>
    apply Clean.nat
    have h := Nat.add_le_add hx.fst.number hx.snd.number
    rw [← mul_two,← pow_succ] at h
    exact h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
  case nmul =>
    apply Clean.nat
    have h := Nat.mul_le_mul hx.fst.number hx.snd.number
    rw [← Nat.pow_add] at h
    exact hv ▸ h
  case nsub => exact Clean.nat ((Nat.sub_le _ _).trans k.fst.number)
  case ndiv => exact Clean.nat ((Nat.div_le_self _ _).trans k.fst.number)
  case nmod => exact Clean.nat ((Nat.mod_le _ _).trans k.fst.number)
  all_goals intro j g; cases g

end WLMI.ThreadBits.Indexing
