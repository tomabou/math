import NR15.Root.HiBand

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

def lower (n : ℕ) [NeZero n] (f : Replace.Packet F) (d : ℕ) :=
  scan (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F))
    (fun k M => if d ≤ tier n f k then (Old.advance n f k).comp M else M)

theorem lower_zero (f : Replace.Packet F) (k : ℕ) :
    lower n f 0 k = Old.basis n f k := by
  simp [lower,Old.basis]

theorem next_lower :
    lower n f d (k+1) =
      if d ≤ tier n f k then (A k).comp (lower n f d k) else lower n f d k := rfl

namespace Proper
variable (a₀ : Proper n f)
include a₀

theorem outer (u : k < U) (b : i ∉ P k) :
    A k (axis F i) = axis F i := by
  have q : D k i = 0 := Classical.byContradiction fun e => b (a₀.active _ u _ e)
  rw [advance_axis,q,zero_smul,add_zero]

theorem remains (u : k < U) (w : tier n f k ≥ d) (b : i ∉ P k) :
    A k (chunk n f d k b₀ (axis F i)) = chunk n f d k b₀ (axis F i) := by
  by_cases m : Trace f i d k
  · obtain ⟨l,e,r,q⟩ := m
    have p : H l ∉ P k := by
      intro c
      exact (a₀.none u w c) ⟨l,e,(known a₀.marked (e.trans u)).1,q⟩
    rw [a₀.act u.le e r q,map_add,map_smul,a₀.outer u p,a₀.outer u b]
  rw [skip m,a₀.outer u b]

theorem bump (u : k < U) (w : tier n f k = d) :
    chunk n f d (k+1) 1 = (A k).comp (chunk n f d k 1) := by
  apply axes
  intro i
  rw [LinearMap.comp_apply]
  by_cases m : i ∈ P k
  · rw [a₀.act u (Nat.lt_succ_self k) m w,a₀.idle u w.ge m,advance_axis,one_mul]
  rw [a₀.unchanged u (fun h => m h.1),a₀.remains u w.ge m]

theorem swap (u : k < U) (w : tier n f k ≥ d) :
    (A k).comp (chunk n f d k b₀) = (chunk n f d k b₀).comp (A k) := by
  apply axes
  intro i
  rw [LinearMap.comp_apply,LinearMap.comp_apply]
  by_cases m : i ∈ P k
  · rw [a₀.idle u w m,advance_axis,map_add,map_smul,a₀.idle u w m,
      a₀.idle u w (known a₀.marked u).1]
  rw [a₀.outer u m,a₀.remains u w m]

theorem factor (u : k ≤ U) (d : ℕ) :
    lower n f d k = (chunk n f d k 1).comp (lower n f (d+1) k) := by
  induction k with
  | zero =>
    apply axes
    intro i
    have m : ¬ Trace f i d 0 := by simp [Trace]
    exact (skip (b₀:=1) m).symm
  | succ k ih =>
    specialize ih (Nat.le_of_succ_le u)
    rw [next_lower,next_lower,ih]
    rcases lt_trichotomy (tier n f k) d with p|p|p
    · have v : chunk n f d (k+1) (1:F) = chunk n f d k 1 :=
        axes (fun _ => a₀.unchanged u (fun y => p.ne y.2))
      rw [ite_eq_right p.not_ge,ite_eq_right ((Nat.lt_succ_of_lt p).not_ge),v]
    · rw [ite_eq_left p.ge,ite_eq_right (by omega),a₀.bump u p,LinearMap.comp_assoc]
    have v : chunk n f d (k+1) (1:F) = chunk n f d k 1 :=
      axes (fun _ => a₀.unchanged u (fun y => p.ne' y.2))
    rw [ite_eq_left p.le,ite_eq_left (show d + 1 ≤ tier n f k from p),v,← LinearMap.comp_assoc,a₀.swap u p.le,LinearMap.comp_assoc]

end Proper
end Logbook
end NR15.Root.High
