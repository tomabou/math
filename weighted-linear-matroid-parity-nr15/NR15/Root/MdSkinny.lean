import NR15.Root.MdSweepPay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Thin
open NR15.Hull NR15.Filtered NR53.Skew
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur
open NR53.Postorder NR53.Postorder.Split NR53.Contacts.Remap
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {α : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ} {r₀ : Bool}
  {T : FamilyOut F (Fin n)} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {m : Mem Bool} {Z : List (Fin n)} {D : Postorder.Split.Table} {p₀ : Mem ℕ}
  {ι : Type*} {S : ι → ℝ} {δ : ℝ}

open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Fold
open NR53.Phys.Reader.Collect NR53.Phys.Reader.Collect.Balance NR53.Front.Pile
open NR15.Root.Slice NR53.Branched.Reduce
local notation "pt" => NR53.Postorder.Split.cut
variable {o : ℕ}

open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested NR15.Root.Mid
variable {γ : Upper (Fin n)} {ρ : Fin n → Fin n} {χ : Fin n → Bool}

open NR53.Branched.Rescan.Period NR53.Branched.UpperFile
open NR53.Postorder.Split.Pages.LocalPath NR53.Wedge.Recover
open NR53.Wedge.Spin.Deferred.Nested.Cut

open NR53.Wedge.Spin.Deferred.Nested.Cut.Lens
open NR15.Root.Needles
variable {z : Lens F}
local notation "idx" => NR53.Wedge.Spin.Deferred.Nested.Cut.Lens.rank

variable {X Y : Grid F} {j₀ : ℕ} {M : ℕ}
def coefficient (κ : Replace.Packet F) (k i : ℕ) :=
  κ.2.2 k i - if i = (κ.2.1.2 k).1 then 1 else 0

def size (κ : Replace.Packet F) (d k i : ℕ) :=
  if (κ.2.1.2 k).2.2.2.2 i then d else 0

def add (κ : Replace.Packet F) (k : ℕ) (Y : Grid F) (i j : ℕ) :=
  Y i j + coefficient κ k i * Y (κ.2.1.2 k).1 j

def row (κ : Replace.Packet F) (d k : ℕ) (Y : Grid F) (i : ℕ) :=
  let b := tab 0 (size κ d k i) (add κ k Y i)
  if (κ.2.1.2 k).2.2.2.2 i then b else Y i

def turn (n d : ℕ) (κ : Replace.Packet F) (k : ℕ) (Y : Grid F) :=
  tab (fun _ => 0) n (row κ d k Y)

def build (n d : ℕ) (κ : Replace.Packet F) (X : Grid F) :=
  scan X (fun j Y => turn n d κ (κ.1-1-j) Y)

def column (n : ℕ) (X : Grid F) (j : ℕ) := fun i : Fin n => X i.val j

variable (p : Match.Straight n χ κ)
include p

theorem coeff (u : k < κ.1) (i : Fin n) : coefficient κ k i.val = Old.delta n κ k i := by
  have y : (orderTag n κ).col k i = κ.2.2 k i.val :=
    rectangle_in κ.2.2 u i.isLt
  rw [Old.delta,Wedge.offset,y,coefficient,p.addr _ u,Skew.axis,Pi.single_apply]
  simp [Fin.ext_iff,eq_comm]

theorem once (u : k < κ.1) (j : ℕ) (w : j < d) :
    column n (turn n d κ k Y) j = Reel.step n κ k *ᵥ column n Y j := by
  funext i
  rw [column,turn,tab_in _ _ i.isLt,row,Reel.step,change_vector]
  by_cases h : (κ.2.1.2 k).2.2.2.2 i.val = true
  · simp only [size,h,ite_true,tab_in _ _ w,add,coeff p u,p.addr _ u,column]
  have l : Old.delta n κ k i = 0 := Classical.byContradiction (fun x => h (p.inside k u i x))
  simp [h,l,column]

theorem run (j : ℕ) (w : j < d) (u : k ≤ κ.1) :
    series (Reel.step n κ) κ.1 *ᵥ column n X j =
      series (Reel.step n κ) (κ.1-k) *ᵥ column n (build n d κ X k) j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ih (Nat.le_of_succ_le u),show κ.1-k=κ.1-1-k+1 by omega,
      show κ.1-(k+1) = κ.1-1-k by omega]
    have l : build n d κ X (k+1) = turn n d κ (κ.1-1-k) (build n d κ X k) := rfl
    rw [l,once p (by omega) j w,series,taken trivial,Matrix.mulVec_mulVec]

def push (n d : ℕ) (κ : Replace.Packet F) (X : Grid F) :=
  build n d κ X κ.1

theorem done (j : ℕ) (w : j < d) :
    column n (push n d κ X) j = series (Reel.step n κ) κ.1 *ᵥ column n X j := by
  rw [run p j w le_rfl,Nat.sub_self,series,Filtered.empty,one_mulVec]
  rfl

omit p [NeZero n]

def cellTime (κ : Replace.Packet F) (d k i : ℕ) := (size κ d k i : ℝ) + 1

def cost (n d : ℕ) (κ : Replace.Packet F) (k : ℕ) :=
  1 + ∑ i ∈ range n, cellTime κ d k i

theorem positive (κ : Replace.Packet F) (n d k : ℕ) : 1 ≤ cost n d κ k := by
  apply le_add_of_nonneg_right
  unfold cellTime
  positivity

theorem per (e : ∀ i : Fin n, (Perch.stack κ i).card ≤ M) (d : ℕ) (i : Fin n) :
    ∑ k ∈ range κ.1, cellTime κ d k i.val ≤ (M:ℝ)*d+κ.1 := by
  have h (k) : cellTime κ d k i.val =
      (if i ∈ Old.area n κ k then (d:ℝ) else 0) + 1 := by
    unfold cellTime size
    split <;> rename_i q
    · simp only [ite_eq_left (show i ∈ Old.area n κ k from q)]
    simp only [ite_eq_right (show i ∉ Old.area n κ k from q),Nat.cast_zero]
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul,
    mul_one]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (e i))
    (Nat.cast_nonneg _)) _

def budget (n d l M : ℕ) := (l:ℝ)+1 + (n:ℝ)*(M*d+l:ℝ)

theorem total (e : ∀ i : Fin n, (Perch.stack κ i).card ≤ M) (d : ℕ) :
    ∑ k ∈ range κ.1, cost n d κ (κ.1-1-k) ≤ budget n d κ.1 M := by
  rw [Finset.sum_range_reflect (fun k => cost n d κ k)]
  unfold cost
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sum_comm]
  have y := Finset.sum_le_sum (s:=univ) (fun i _ => per e d i)
  rw [Fin.sum_univ_eq_sum_range (fun i => ∑ k ∈ range κ.1, cellTime κ d k i),sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul] at y
  exact add_le_add (le_add_of_nonneg_right zero_le_one) y

end NR15.Root.Thin
