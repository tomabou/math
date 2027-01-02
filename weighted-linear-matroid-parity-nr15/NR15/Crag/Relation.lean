import NR15.Crag.Replay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Crag

open NR53 NR15.Root.High NR15.Root.High.Logbook
open scoped Classical
open Finset Matrix NR53.Skew NR53.Wedge

open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s h : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
  {A B : Matrix (Fin n) (Fin n) F} {r w : Fin n → Fin n}
local notation "P" => Old.area n f
local notation "U" => Prod.fst f
local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Phys.Bands NR15.Flag.Ordered NR15.Flag.Aux
open NR53.Phys.Bands.Level (depth past label)

variable {R : Refill.File F} {L : Set (Fin n)} {D : Plate F n}
  {u v : Fin n → Fin n → F} {φ : Ext F (Fin n → F) →ₗ[F] F}
open NR15.Lith

structure Relation (x : Cabinet F) (R : Refill.File F) (i : Fin n) (a k : ℕ) : Prop where
  root : bottom x i = R.root i.val
  pos : a < depth x i.val
  size : (R.pile n k i).2.1 = depth x i.val - a
  eq : ∀ t < depth x i.val - a,
    fragment x i t = shaft (R.pile n k i) (R.cell i.val k).1 t

namespace Relation
variable (z : Relation x R i a k)
include z

theorem initial : ((R.pile n k i).2.2 0).2.1 = R.root i.val ∧
    ((R.pile n k i).2.2 0).1 = 0 := by
  have q := starts R i.val k
  rw [Starts,ite_eq_right (show (R.cell i.val k).2.2.2.1 ≠ 0 from
    (Nat.sub_pos_of_lt z.pos).ne' ∘ (z.size.symm.trans ·))] at q
  exact q

theorem heads (m : t < depth x i.val - a) :
    ((x.2 i.val).2.2 t).2.1 = ((R.pile n k i).2.2 t).2.1 := by
  have v := z.size
  have y := z.pos
  cases t with
  | zero =>
    have d := z.root.trans z.initial.1.symm
    rw [bottom,Level.label,ite_eq_right (show depth x i.val ≠ 0 by omega),Nat.sub_self] at d
    exact d
  | succ t =>
    have d := congrArg Prod.fst (z.eq t (by omega))
    have u : t+1 ≠ (x.2 i.val).2.1 := show t+1 ≠ depth x i.val from by omega
    rw [Logbook.fragment,shaft,shaft,ite_eq_right u,ite_eq_right (show t+1 ≠ (R.pile n k i).2.1 by omega)] at d
    exact d

theorem ground (m : t < depth x i.val - a) (b : TrueDepth (x.2 i.val)) :
    ((x.2 i.val).2.2 t).1 = ((R.pile n k i).2.2 t).1 := by
  have v := z.size
  have d : t < (x.2 i.val).2.1 := show t < depth x i.val from by omega
  cases t with
  | zero => exact ((b.below 0 d).mpr rfl).trans z.initial.2.symm
  | succ t =>
    have h := congrArg (fun r => r.2.1) (z.eq t (by omega))
    simp only [Logbook.fragment,shaft,shaft,ite_eq_right d.ne,ite_eq_right (show t+1 ≠ (R.pile n k i).2.1 by omega)] at h
    exact h

theorem clone : Twig.Clone (past x a i) (R.pile n k i) := by
  constructor
  · rw [Level.past_depth,z.size]
  · intro t h
    rw [Level.past_depth] at h
    rw [Level.past_data,z.heads h]
  · intro t h
    rw [Level.past_depth] at h
    rw [Level.past_data]
    exact congrArg (fun r => r.2.2) (z.eq t h)

theorem cost (b : TrueDepth (x.2 i.val)) : buried i (past x a i) = buried i (R.pile n k i) := by
  rw [buried,buried,Level.past_depth,z.size]
  apply sum_congr rfl
  intro t h
  rw [Level.past_data,z.heads (mem_range.mp h),z.ground (mem_range.mp h) b]

end Relation

end NR15.Crag
