import FastLDMI.Numeric.Dynamic.Observation
import FastLDMI.Numeric.Dynamic.MarginCode
import FastLDMI.Numeric.Dynamic.Transfer

/-!
# Physical interfaces for one medium-range preparation

At a fixed numerical tree and command input, the frame describes saved
bits, pending-record values and the validity of a partial opening. The
start, extension and commit requests are separate. None of these
requests needs a bound on the number of extensions or the total number
of exposures in a period.
-/

namespace FastLDMI.Numeric.Dynamic.Margin

open Dispatch Machine Scaling Finset

variable {n M u R D ρ T L s i p q : ℕ}

variable {I A X Y : Type} [Fintype I] [DecidableEq I]

structure Frame (I Y X : Type) where
  origin : Finset I
  old : I → Mark
  original : ℕ
  bits : Y → Finset I
  stored : Y → ℕ
  sound : Y → ℕ → Prop
  result : X → Prop
  saved : X → Finset I
  marks : X → I → Mark
  reserve : X → ℕ

def Frame.Good (F : Frame I Y X) (y : Y) (s p : ℕ) :=
  F.sound y s ∧ p = (candidate F.old F.origin (F.bits y)).card

def Frame.pre (F : Frame I Y X) (fee : ℕ) :=
  wallet fee F.original F.old F.origin

def Frame.post (F : Frame I Y X) (fee : ℕ) (x : X) :=
  wallet fee (F.reserve x) (F.marks x) (F.saved x)

theorem Frame.Good.bound {F : Frame I Y X} {y : Y}
    (h : F.Good y s p) (size : Fintype.card I ≤ n) : p ≤ n :=
  h.2 ▸ (card_le_univ _).trans size

structure Spec (W : Tasks A Y X) (F : Frame I Y X) (a : A) (M R D L fee : ℕ) : Prop where
  start : ∃ y p c, W.start (a,8*L) (y,p) c ∧ F.Good y (8*L) p ∧
    c + F.stored y ≤ F.original + fee*(M*root (8*L) + flips F.origin (F.bits y))
  expand : ∀ {y s p}, F.Good y s p → 8*L ≤ s → R*s ≤ M →
    ∃ v q c, W.expand (y,R*s) (v,q) c ∧ F.Good v (R*s) q ∧
      Extends F.origin (F.bits y) (F.bits v) ∧
      c + F.stored v ≤ F.stored y + fee*(M*root (R*s) + flips (F.bits y) (F.bits v))
  finish : ∀ {y v s p q c}, F.Good y s p → 8*L ≤ s → R*s ≤ M →
    W.expand (y,R*s) (v,q) c → F.Good v (R*s) q → q ≤ limit R D p →
    ∃ x d, W.finish (v,s,p) x d ∧ F.result x ∧ F.saved x = F.bits v ∧
      Observation F.old (F.marks x) F.origin (F.bits y) (F.saved x) ∧
      d + F.reserve x ≤ F.stored v +
        fee*(M*root (R*s) + (flips F.origin (F.saved x) + changed F.old (F.marks x)))

def stepFactor (D R ρ : ℕ) := (128*(D+1)+1) * stretch R ρ

def multiplier (n D R ρ : ℕ) := factor ((bits n+2)*stepFactor D R ρ) (R^D)

variable {F : Frame I Y X} {W : Tasks A Y X} {a : A} {fee : ℕ}

def Accum (F : Frame I Y X) (M L R D ρ fee i : ℕ) (y : Y) (elapsed : ℕ) :=
  elapsed + F.stored y ≤ F.original +
    fee*((i+1)*(stepFactor D R ρ*(M*root L)) + flips F.origin (F.bits y))

def Done (F : Frame I Y X) (n M L R D ρ fee : ℕ) (x : X) (elapsed : ℕ) :=
  F.result x ∧ elapsed + F.post fee x ≤ F.pre fee +
    multiplier n D R ρ * fee * (M*root L + changed F.old (F.marks x))

theorem single {h overhead cost previous next extra : ℕ}
    (cfg : Config n M u R D ρ) (rate : 0 < fee)
    (width : h ≤ stretch R ρ * L) (meter : overhead ≤ 128*(D+1))
    (paid : cost + next ≤ previous + fee*(M*root h + extra)) :
    overhead + cost + next ≤ previous +
      fee*(stepFactor D R ρ*(M*root L) + extra) := by
  let total := stretch R ρ*(M*root L)
  have positive : 0 < total := Nat.mul_pos cfg.spos (Nat.mul_pos cfg.mpos (root_pos L))
  have bound : M*root h ≤ total := by
    calc
      _ ≤ M*(stretch R ρ*root L) := Nat.mul_le_mul_left _ (root_margin cfg.spos width)
      _ = total := by unfold total; ring
  have e := (Nat.mul_le_mul_left fee (Nat.add_le_add_right bound extra))
  have charge : overhead ≤ fee*(128*(D+1)*total) := by
    calc
      _ ≤ 128*(D+1) := meter
      _ ≤ 128*(D+1)*(fee*total) := Nat.le_mul_of_pos_right _ (Nat.mul_pos rate positive)
      _ = _ := by ring
  have eq : fee * (stepFactor D R ρ * (M*root L) + extra) =
      fee*(128*(D+1)*total) + fee*(total+extra) := by
    unfold stepFactor total
    ring
  rw [eq]
  omega

end FastLDMI.Numeric.Dynamic.Margin
