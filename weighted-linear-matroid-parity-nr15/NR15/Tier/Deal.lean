import NR15.Tier.Gather
import NR15.Tier.Ledger
import NR15.Tier.WireBridge

/-! Address tables for a real component. A pair index is always
local and basic pairs occupy the leading positions. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew Classical Matrix Finset NR53.Front
open NR53.Phys.Bands NR53.Phys.Bands.Level
variable {F : Type} [Field F] [DecidableEq F]

abbrev Hand (F : Type) := Gather.Split × ℕ × Branched.Addr × Mem ℤ × Wire.Reader.Image F

variable (x : Hand F)
abbrev root := x.2.1
abbrev addr := x.2.2.1
abbrev charge := x.2.2.2.1
abbrev fields := x.2.2.2.2
abbrev file := (fields x).1
abbrev board := (file x).2.1
abbrev map := (fields x).2.1
abbrev Q := (fields x).2.2.1
abbrev K := (fields x).2.2.2
abbrev pairs := Gather.size x.1
abbrev rows := 2*x.1.1.1
abbrev base := Gather.seed x.1
abbrev idx := Gather.index x.1

def owner (x : Hand F) (i : ℕ) := (board x).1.1.1.1.2.1 i
def axisAt (x : Hand F) (i : ℕ) :=
  let j := (addr x).1 (idx x (i/2))
  if i%2 = 0 then j else (addr x).2.1 j

def owns (x : Hand F) (i : ℕ) :=
  decide (i+1 = (file x).1) || decide (owner x (Print.pivot (file x) i) = root x)
def slots (x : Hand F) := enumerate (owns x) (file x).1

def cell (x : Hand F) (i j : ℕ) :=
  if j < rows x then (if i = j then (1:F) else 0) else K x (axisAt x i) (axisAt x j)
def grid := rectangle (rows x) (2*pairs x) (cell x)
def cost := tab 0 (pairs x) (fun i => charge x (idx x i))
abbrev input : NR53.Input F := ((rows x,pairs x),grid x,cost x)
def axes := tab 0 (2*pairs x) (axisAt x)
def lines := tab 0 (pairs x) id
def data : Sector.Data F :=
  (input x,base x,(lines x,axes x),(slots x).1,(slots x).2,file x)
abbrev selected : Selection (pairs x) := univ.filter (fun i : Fin (pairs x) => base x i.val)
abbrev Axis := Fin (pairs x) × Bool

theorem index_bound (j : Axis x) : 2*j.1.val + leg j.2 < 2*pairs x := by
  unfold leg
  split <;> omega

def number : Axis x ≃ Fin (2*pairs x) :=
  Equiv.ofBijective (fun j => ⟨2*j.1.val+leg j.2,index_bound x j⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_,by simp [Axis,Fintype.card_prod,mul_comm _ 2]⟩
    rintro ⟨i,(_|_)⟩ ⟨j,(_|_)⟩ e <;>
      simp [Fin.ext_iff,leg] at e ⊢ <;> omega)

theorem number_eq (j : Axis x) : (number x j).val = 2*j.1.val + leg j.2 := rfl

theorem mem_selected (i : Fin (pairs x)) : i ∈ selected x ↔ i.val < x.1.1.1 := by
  change i ∈ (univ.filter (fun i : Fin (pairs x) => base x i.val)) ↔ _
  rw [mem_filter,and_iff_right (mem_univ i),base,Gather.seed,tab_in _ _ i.isLt,Gather.major,decide_eq_true_eq]

theorem selected_count : (selected x).card = x.1.1.1 := by
  let f : Fin x.1.1.1 → ↥(selected x) := fun i =>
    ⟨⟨i.val,i.isLt.trans_le (Nat.le_add_right _ _)⟩,(mem_selected x _).mpr i.isLt⟩
  have v : Function.Bijective f := by
    refine ⟨fun i k h => Fin.ext (congrArg (fun j : ↥(selected x) => j.val.val) h),
      fun i => ⟨⟨i.val.val,(mem_selected x _).mp i.property⟩,rfl⟩⟩
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr (Equiv.ofBijective f v)).symm

theorem order : Roll.Order (selected x) (rows x) (lines x) (number x) := by
  refine ⟨fun i b => ?_,fun i b => ?_,by rw [selected_count]⟩
  · rw [lines,tab_in _ _ i.isLt,number_eq]
    rfl
  rw [mem_selected,number_eq]
  unfold rows
  cases b <;> simp [leg] ; omega

theorem matrix (i : Fin (rows x)) (j : Axis x) :
    (input x).matrix i j = cell x i.val (number x j).val :=
  rectangle_in _ i.isLt (index_bound x j)

theorem fee (i : Fin (pairs x)) :
    (input x).weight i = charge x (idx x i.val) :=
  tab_in 0 (fun i => charge x (idx x i)) i.isLt

end NR15.Tier.Deal
