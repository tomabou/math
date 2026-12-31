import Rank2.SymbolRun.Complete
import Rank2.FiniteHeight.Support

/-! The two semantic obligations for a program. Correctness holds
over every field. The height certificate is requested in characteristic
zero. Both checks follow only the branch actually taken. -/
set_option autoImplicit false
namespace Rank2.Synth
open Audit

def Universal (zeroOnly : Bool) (p : Fml) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (x : ℕ → K), (zeroOnly = true → CharZero K) → p.holds x

variable {n p m b : ℕ} {K : Type} [Field K] [DecidableEq K]
    {full : Bool} {t : Candidate n p m}

def finiteTest (full : Bool) (t : Candidate n p m) (b : ℕ) (zeroOnly : Bool) : Fml :=
  forward full (if zeroOnly then finiteProbe (size n p m) b else fun _ => .yes)
    t (start _)

def Approved (full : Bool) (t : Candidate n p m) (b : ℕ) : Prop :=
  ∀ z, Universal z (finiteTest full t b z)

def dataRegs (n p m : ℕ) (x : ℕ → K) : Fin (size n p m) → K :=
  fun i => x i.val

theorem admitted (ht : Approved full t b) (x : ℕ → K) :
    (post n p m full (t.run (fun _ => 0) (dataRegs n p m x)).val).holds x :=
  (forward_sound (h:=fun _ => 0) (b:=0) (ok:=fun _ => .yes) (fun _ _ => le_rfl)
    t (start _) (full:=full) (x:=x) (ht false K x (by simp))).1

theorem admitted_zero (ht : Approved full t b) [CharZero K] (x : ℕ → K)
    (h : K → ℕ) (B : ℕ)
    (hb : ∀ s : Tm, Fraction x b (s.eval x) → h (s.eval x) ≤ B) :
    (t.run h (dataRegs n p m x)).peak ≤ B :=
  (forward_sound (ok:=finiteProbe (size n p m) b) (full:=full)
    (fun s hs => hb s (finiteProbe_sound hs)) t (start _)
    (ht true K x (fun _ => inferInstance))).2

end Rank2.Synth
