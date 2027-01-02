import NR15.Tier.SrLinkBill
import NR53.Amortized

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Forecast
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}


open Postorder.Split Contacts.Remap Branched.Refill Old Sparse
variable {file : Refill.File F} {vs : Fast.Ranges}
  {init : Fin n → ℤ} {form₀ : Form F (Fin n → F)}
  {o k m : ℕ} {rr : Route F n Y} {disp : Display F} {trial : Mem F}


variable {i₀ : ι → ℕ} {h₀ : ι → Handle F} {w₁ : ι → Paper F}
  {x₀ : ι → Sparse.Input F} {v₀ : ι → RouteState F}
  {u₀ : ι → Sparse.Stage F} {y₁ : ι → Display F}
  {d₀ : ι → Header} {z₁ : ι → Canvas F} {r₁ : ι → Dual.View F}


def fuel (n a b : ℕ) := allowance n a + (b:ℝ)*areaCost n a

theorem allowance_le (n a b : ℕ) : allowance n a ≤ fuel n a b :=
  le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (area_room _ _).1))

theorem fuel_pos (n a b : ℕ) : 1 ≤ fuel n a b :=
  (Sparse.enough _ _).trans (allowance_le ..)

theorem sum_le (n a : ℕ) {m : ℕ} (ticks : ℕ → ℕ) (e : m ≤ 4*a+2) :
    ∑ j ∈ range m, levy n a (ticks j) ≤ 10*fuel n a (∑ j ∈ range m,ticks j) := by
  simp only [levy,← sum_mul,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,
    ← Nat.cast_sum]
  rw [mul_left_comm,add_mul,add_comm]
  exact mul_le_mul_of_nonneg_left (add_le_add_left (Sparse.count_le n a e) _) (by norm_num)

variable {s₁ : ι → ℕ → RouteState F} {t₁ : ι → ℕ → ℕ}

theorem paid_path (x : ι → Sparse.Input F)
    (t : ∀ i, Extent (n₀ i) (a₀ i) (x i).1.1)
    (v : ∀ i, (x i).1.2.1 = (n₀ i,a₀ i))
    (j : ∀ i, s₁ i 0 = seed (prep (x i)) (x i).2.2)
    (q : ∀ i, ∀ k < (x i).limit, Link (n₀ i) (a₀ i) (prep (x i)) k
      (s₁ i k) (s₁ i (k+1)) (t₁ i k))
    (g : ∀ i, b₀ i = ∑ k ∈ range (x i).limit,t₁ i k) :
    Paid F x (fun i => s₁ i (x i).limit) (fun i => fuel (n₀ i) (a₀ i) (b₀ i)) := by
  let T := fun i => fuel (n₀ i) (a₀ i) (b₀ i)
  let R := fun i => (x i).limit
  let U := fun i k => levy (n₀ i) (a₀ i) (t₁ i k)
  let y := fun i => (prep (x i),(x i).2.2)
  have r := Paid.input (F:=F) (a:=x) (T:=T)
  have b : Budget T := fun _ => fuel_pos .. 
  have p : Paid F x y T := ((paid_prep x t).mono (fun _ => allowance_le ..)).pair r.snd.snd
  have z := ((paid_seed y v (fun i => (t i).width) (fun i => (t i).blocks)).mono
    (fun i => allowance_le _ _ (b₀ i))).congr (fun i => (j i).symm)
  have a : Paid F y (fun i => s₁ i (R i)) T := by
    refine Paid.amortized (s:=s₁) (U:=U) (n:=R) b
      (fun _ _ _ => (area_room _ _).1.trans (levy_le ..)) 10 ?_
      Paid.input.fst.fst.fst.fst.snd.fst.fst z ?_
    · intro i
      simp only [T,g,Nat.cast_ofNat]
      exact sum_le _ _ _ (t i).blocks
    let r := fun k : Tick R => ((y k.1,k.2.val),s₁ k.1 k.2.val)
    have d := Paid.input (F:=F) (a:=r) (T:=fun k => U k.1 k.2.val)
    exact ((d.fst.fst.fst.pair d.fst.snd).pair d.snd).seq (paid_link _
      (fun k => t k.1) (fun k => q k.1 _ k.2.isLt))
  exact p.seq a

end NR15.Small.Screen.Dual.Forecast
