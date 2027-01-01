import FastLDMI.Audit.Matoya.Atom
import FastLDMI.Audit.Field.Address

/-! # Erasure of a native instruction and determinacy of all its operands -/
namespace FastLDMI.Audit.Matoya
open LDMI
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 420000
variable {K A B C D I : Type}

open Report

theorem retype.unchanged {decode : B → A} {x : A} {u : Report K B}
    (h : retype decode x u) : u.erase.aliases decode x :=
  ⟨h.1,by simp [erase,h.2.1,Step.event],h.2.2⟩

theorem retype.unique {decode : B → A} {x : A} {u v : Report K B}
    (f : Function.Injective decode) (h : retype decode x u) (g : retype decode x v) : u = v := by
  have value := f (h.1.trans g.1.symm)
  have ops := h.2.1.trans g.2.1.symm
  have peak := h.2.2.trans g.2.2.symm
  cases u; cases v
  simp only [Report.mk.injEq] at *
  exact ⟨value,ops,peak⟩

variable [Field K] [DecidableEq K] {z : K → Bool}
variable {f : A → B} {a : Atom (arithmetic K ℚ) f} {x : A} {r t : Report K B}

theorem fire.erase (e : ZeroOracle z) (v : fire z a x r) : a.Fires x r.erase := by
  rw [Atom.fires_iff]
  cases a <;> rw [fire] at v
  case isZero =>
    rw [v]
    rw [show z x = decide (x = 0) from Bool.eq_iff_iff.mpr ((e x).trans decide_eq_true_iff.symm)]
    rfl
  case wzero =>
    rw [v]
    simp only [result,Signed.out,Int.cast_zero]
    rfl
  case plus =>
    obtain ⟨a,b,rfl,rfl⟩ := v
    simp only [result,Signed.out,Int.cast_add]
    rfl
  case minus =>
    obtain ⟨a,b,rfl,rfl⟩ := v
    simp only [result,Signed.out,Int.cast_sub]
    rfl
  case le =>
    obtain ⟨a,b,rfl,rfl⟩ := v
    simp only [Atom.fire,arithmetic,words,Int.cast_le]
    rfl
  case eqIdx d =>
    cases x with
    | mk i j => rw [v,FieldCheck.Address.compare d i j]; rfl
  all_goals first
    | contradiction
    | (rw [v]; rfl)
    | (rw [← Atom.fires_iff]; exact retype.unchanged v)

theorem unique_pair {D : Type} (s : ℤ → ℤ → D) {x : ℚ × ℚ} {u v : D}
    (a : ∃ i j, x = words i j ∧ u = s i j)
    (b : ∃ i j, x = words i j ∧ v = s i j) : u = v := by
  obtain ⟨i,j,rfl,rfl⟩ := a
  obtain ⟨p,q,w,rfl⟩ := b
  have e : (i,j) = (p,q) := words_injective w
  exact congrArg (fun t : ℤ × ℤ => s t.1 t.2) e

theorem fire.unique (v : fire z a x r) (w : fire z a x t) : r = t := by
  cases a <;> rw [fire] at v w
  case plus => exact unique_pair (fun a b => result (.plus a b)) v w
  case minus => exact unique_pair (fun a b => result (.minus a b)) v w
  case le => exact unique_pair (fun a b => single (decide (a ≤ b)) (.le a b)) v w
  case view d => exact retype.unique (Function.LeftInverse.injective d.bits_encode) v w
  case pack d => exact retype.unique (Function.LeftInverse.injective d.pack_unpack) v w
  case unpack d => exact retype.unique (Function.LeftInverse.injective d.unpack_pack) v w
  all_goals first | contradiction | exact v.trans w.symm

end FastLDMI.Audit.Matoya
