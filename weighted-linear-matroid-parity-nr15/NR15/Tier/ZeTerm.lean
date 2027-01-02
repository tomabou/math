import NR15.Tier.ZcTags
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Ruler
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Front Phys Branched Branched.Refill
open Postorder.Split Contacts.Remap
open NR15.Radius
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k o t m b l r : ℕ}
  {x y : Refill.File F} {vs ws : Fast.Ranges} {marks : Mem Bool} {μ : Fin n → Prop}
  {i j : Fin n} {δ : ℤ} {v : Fast.Totals} {earliest : Mem ℕ}
  {root : Fin n → Fin n} {H H' : Form F (Fin n → F)} {color : Fin n → Bool}
  {ι : Type*} {T : ι → ℝ}
variable [NeZero n]
local notation "R" => Old.route root x H
local notation "S" => Old.route root y H'
local notation "dv" => Prod.fst vs
local notation "ks" => cut dv k
local notation "ke" => cut dv (k+1)


open NR15.Filtered NR53.Repair.Actual.Sparse
variable {a : ℕ} {sel : Mem Bool} {f : ℕ → Prop} {u : Route F n (Fin n)} {masks : Masks}


def looseMask (s : Masks) (k : ℕ) := (! (s k).2) && (! (s k).1)
def chargedMask (s : Masks) (k : ℕ) := (s k).1

theorem Correct.loose (d : Correct u (R) ws μ δ x.count masks) (p : o < x.count) :
    looseMask masks o = true ↔ looseRow u (R) (checkpoints ws.1) μ δ o := by
  rw [looseMask,looseRow,← d.hold _ p,← d.charge _ p]
  simp

def term (x : Refill.File F) (vs : Fast.Ranges) (sel : Mem Bool) (k b i : ℕ) :=
  let t := vs.2.2 k i
  if t < cut vs.1 k then 0
  else if t < cut vs.1 k + b then (if sel t then Fast.delta x t i else 0)
  else 0

def point (n : ℕ) (x : Refill.File F) (vs : Fast.Ranges) (sel : Mem Bool) (k b : ℕ) :=
  fun i : Fin n => term x vs sel k b i.val

theorem point_zero : point n x vs sel k 0 = 0 := by
  funext i
  unfold point term
  dsimp
  split <;> simp_all

theorem point_step (h : Sparse.Listed n a x vs) (p : k < vs.1.1)
    (e : b < blockSize dv k) :
    point n x vs sel k (b+1) =
      point n x vs sel k b + if sel (ks+b) then Old.delta n x.tape (ks+b) else 0 := by
  have v := (h.around p e).2
  funext i
  rw [Pi.add_apply]
  unfold point term
  dsimp only
  by_cases u : vs.2.2 k i.val = ks+b
  · rw [u,ite_eq_right (not_lt.mpr (Nat.le_add_right _ _)),ite_eq_left (by omega :
      ks + b < ks + (b+1)),h.value v,ite_eq_right (lt_irrefl _),ite_self,zero_add]
    split <;> rfl
  have t : Old.delta n x.tape (ks+b) i = 0 :=
    Classical.byContradiction fun y => u (h.occurs p i e y)
  have d : (if sel (ks+b) then Old.delta n x.tape (ks+b) else 0) i = 0 := by
    split
    · exact t
    rfl
  simp only [d,add_zero,show vs.2.2 k i.val < ks + (b+1) ↔ vs.2.2 k i.val < ks + b by omega]

end NR15.Ruler
