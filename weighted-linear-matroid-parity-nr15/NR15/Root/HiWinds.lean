import NR15.Root.HiFactor
import NR53.UncutApply

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

open NR15.Ridge
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
variable {r d : ℕ}


open NR53.Wedge NR53.Skew NR53.Wedge.Spin NR53.Phys.Reader NR53.Phys.Reader.Collect
variable [NeZero n] {I : Set ℕ} {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
local notation "H" => Old.pin n f
local notation "D" => Old.delta n f
local notation "A" => Old.advance n f

variable {b₀ : F} {h : Proper n f}

open Matrix
variable {B C G : Matrix (Fin n) (Fin n) F}

theorem compose_change :
    Uncut.change (Uncut.change C M) N = Uncut.change C (M.comp N) := by
  ext i j
  exact Uncut.apply_change _ _ _ _

def outbound (n : ℕ) [NeZero n] (f : Replace.Packet F) (C : Matrix (Fin n) (Fin n) F) :=
  scan C (fun d G => Uncut.change G (chunk n f d f.1 1))

def inbound (n : ℕ) [NeZero n] (f : Replace.Packet F) :
    ℕ → Matrix (Fin n) (Fin n) F → Matrix (Fin n) (Fin n) F
  | 0,C => C
  | d+1,C => inbound n f d (Uncut.change C (chunk n f d f.1 (-1)))

namespace Proper
variable (a₀ : Proper n f)
include a₀

theorem out_eq (d : ℕ) (C : Matrix (Fin n) (Fin n) F) :
    Uncut.change (outbound n f C d) (lower n f d U) =
      Uncut.change C (Old.basis n f U) := by
  induction d with
  | zero => rw [lower_zero]; rfl
  | succ d ih =>
    rw [← ih,a₀.factor le_rfl d]
    exact compose_change

theorem in_eq (d : ℕ) (C : Matrix (Fin n) (Fin n) F) :
    Uncut.change (inbound n f d C) (Old.basis n f U) = Uncut.change C (lower n f d U) := by
  induction d generalizing C with
  | zero => rw [lower_zero]; rfl
  | succ d ih =>
    rw [inbound,ih,a₀.factor le_rfl d,compose_change,
      ← LinearMap.comp_assoc,a₀.cancel le_rfl d,LinearMap.id_comp]

end Proper
end Logbook
end NR15.Root.High
