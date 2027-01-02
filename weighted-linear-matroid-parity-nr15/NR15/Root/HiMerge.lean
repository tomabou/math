import NR15.Root.HiWinds
import NR15.Root.HiTapes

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

def transfer (n : ℕ) [NeZero n] (f g : Replace.Packet F)
    (d : ℕ) (C : Matrix (Fin n) (Fin n) F) :=
  inbound n g d (outbound n f C d)

theorem Shadow.used (w : Shadow n f g a) (t₀ : ∀ i : Fin n, count g i V ≤ count f i U + b)
    (e : k < V) (m : a+b+1 ≤ tier n g k) : k ∈ Used n f g a := by
  obtain ⟨i,h,_⟩ := w.new.named k e
  rw [tier_eq w.new e h] at m
  have := t₀ i
  have := up h e
  obtain ⟨l,u,r,x⟩ := selected (f:=f) (i:=i) (t:=U) (a:=count g i k) (by omega)
  have := up r u
  have v := deepen w.old u r (show a < above f i U l by omega)
  obtain ⟨j,p⟩ := w.saved _ v
  have y := unique (p.mem.mp r) h ((p.count i r).symm.trans x)
  exact ⟨l,v,y ▸ p⟩

theorem Passage.same_lower (c : Passage n f g I) (a₀ : Proper n f) (a₁ : Proper n g)
    (s : ∀ k < U, d ≤ tier n f k → k ∈ I) {k : ℕ} (v : k ≤ U) :
    lower n f d k = lower n g d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [next_lower,next_lower,ih (Nat.le_of_succ_le v),← c.tier_eq a₀.marked a₁.marked v]
    by_cases e : d ≤ tier n f k
    · rw [c.shift a₀ a₁ v (s k v e)]
    rw [ite_eq_right e,ite_eq_right e]

theorem Passage.changed (c : Passage n f g I) (a₀ : Proper n f) (a₁ : Proper n g)
    (s : ∀ k < U, d ≤ tier n f k → k ∈ I) (C : Matrix (Fin n) (Fin n) F) :
    Uncut.change (transfer n f g d C) (Old.basis n g V) = Uncut.change C (Old.basis n f U) := by
  have v := c.same_lower a₀ a₁ s le_rfl
  have w : lower n f d U = lower n g d V := v.trans (congrArg (lower n g d) c.len)
  rw [transfer,a₁.in_eq,← w,a₀.out_eq]

end Logbook
end NR15.Root.High
