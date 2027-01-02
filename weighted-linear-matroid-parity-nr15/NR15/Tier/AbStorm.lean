import NR15.Tier.AaStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Review
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
variable {α β γ ω : Spin.Structure (Fin n)} {π P σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r₀ : Bool} {x z : Fin n}
variable [NeZero n] [NeZero m]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F} {D : Data F}
open NR15.Small.Screen.Dual.Terminal NR15.Radius
open Branched.Reduce.Peel

open NR15.Small.Screen.Dual.Forecast.Sprint NR15.Vote
local notation "xp" => problem D j (Data.blocks D j) (Data.ids D j)
local notation "yp" => solver (problem D j (Data.blocks D j) (Data.ids D j))
local notation "μ₀" => fun (i : Fin n) => D.old n i ≠ D.start n i
local notation "μ₁" => fun (i : Fin m) => D.old n (e i) ≠ D.start n (e i)
local notation "Λ" => 8 * ((Data.demand D j : ℕ) : ℤ)
set_option maxHeartbeats 900000

open Branched.Rescan.Renew

open NR15.Log NR15.Filtered
variable {G G' : Matrix (Fin n) (Fin n) F} {op : Sparse.Diagonal F}
  {A₀ B₀ : Matrix (Fin m) (Fin m) F} {H H' : Form F (Fin m → F)}
  {κ' : Replace.Packet F}
local notation "patch" => hot_output solver D
local notation "newAt" => hot_shift solver D b
local notation "P₀" => Old.replay τ (Sparse.Input.file (xp)) H
local notation "P₁" => Old.replay τ (page (yp)) H'
local notation "check" => checkpoints (Prod.fst (Sparse.Input.spans (xp)))

open NR15.Reel


open NR15.Hull
open NR15
local notation "strip₀" => hot_series solver D
local notation "prefix₀" => Splice.form n (hot_series solver D)


variable {cell : Fin n → Fin n}

def paidRows (D : Data F) (cell : Fin n → Fin n) (x : Fin n) (k : ℕ) :=
  univ.filter fun i : Fin n => i ∈ earlier D n k ∧ cell i = x ∧ D.lit i.val = true

theorem paidRows_mono (D : Data F) (cell : Fin n → Fin n) (x : Fin n) (k : ℕ) :
    paidRows D cell x k ⊆ paidRows D cell x (k+1) := by
  intro i a
  obtain ⟨u,⟨j,w,h,z⟩,v⟩ := mem_filter.mp a
  exact mem_filter.mpr ⟨u,⟨j,Nat.lt_succ_of_lt w,h,z⟩,v⟩

theorem Focus.routed_expense (f : Focus D book α J side j γ b (D.ids j) e)
    (iss : Issuer F) (h : HotSolves solver)
    (c : ∀ i k, α.together i k → cell i = cell k) (x : Fin n) :
    6 * (paidRows D cell x j).card + Hull.routedDepth (strip₀ j) (μ₀) cell x ≤
      6 * (paidRows D cell x (j+1)).card := by
  by_cases a : ∃ k < (strip₀ j).2.1.1, Hull.routedHit (strip₀ j) (μ₀) cell x k
  · obtain ⟨k,b,i,v,_,r⟩ := a
    have w := f.area_of_run iss h b v
    have u : Disjoint (paidRows D cell x j) (heightSet n (D.mark j) D.lit) := by
      apply Finset.disjoint_left.mpr
      intro y l m
      exact Set.disjoint_left.mp f.disjoint_prefix (mem_filter.mp l).2.1
        ((f.order.domain _).mpr (mem_filter.mp m).2.1)
    have g : paidRows D cell x j ∪ heightSet n (D.mark j) D.lit ⊆
        paidRows D cell x (j+1) := by
      refine union_subset (paidRows_mono ..) ?_
      intro y t
      obtain ⟨m,y₀,z⟩ := mem_filter.mp t
      have p : y ∈ γ.zone := f.full.size ▸ (f.order.domain y).mpr y₀
      exact mem_filter.mpr ⟨m,⟨j,Nat.lt_succ_self _,f.accepted,y₀⟩,
        (c y i (f.root.one _ p _ w)).trans r,z⟩
    have y := card_le_card g
    rw [card_union_of_disjoint u,f.order.rows] at y
    have d := (Hull.routedDepth_le _ (μ₀) cell x).trans (f.hot_amount iss h).2
    unfold Data.height at d
    omega
  push Not at a
  rw [Hull.routedDepth_zero a,Nat.add_zero]
  exact Nat.mul_le_mul_left _ (card_le_card (paidRows_mono ..))

theorem Prepared.routed_prefix (t : Prepared D book α J side)
    (iss : Issuer F) (h : HotSolves solver)
    (c : ∀ i k, α.together i k → cell i = cell k)
    (x : Fin n) (v : k ≤ D.size) :
    Hull.routedDepth (prefix₀ k) (μ₀) cell x ≤ 6 * (paidRows D cell x k).card := by
  induction k with
  | zero =>
    have r : Hull.routedDepth (prefix₀ 0) (μ₀) cell x = 0 := Hull.routedDepth_empty n _ cell x
    exact r.trans_le (Nat.zero_le _)
  | succ k ih =>
    have b : k < D.size := v
    have p := ih (Nat.le_of_succ_le v)
    have s : Splice.Sound n (prefix₀ k) :=
      Splice.sound (fun i a => t.hot_item iss h (a.trans b))
    have r : Hull.routedDepth (prefix₀ (k+1)) (μ₀) cell x =
        Hull.routedDepth (prefix₀ k) (μ₀) cell x + Hull.routedDepth (strip₀ k) (μ₀) cell x :=
      Hull.routedDepth_join s (t.hot_item iss h b) _ _ _
    rw [r]
    by_cases a : D.accept k = true
    · obtain ⟨_,_,_,f⟩ := t.focus b a
      let : NeZero (D.ids k).1.1 := ⟨f.nonempty.ne'⟩
      exact (Nat.add_le_add_right p _).trans (f.routed_expense iss h c x)
    have w : Hull.routedDepth (strip₀ k) (μ₀) cell x = 0 := by
      rw [hot_series,Review.hot_item,ite_eq_right a,t.width]
      exact Hull.routedDepth_empty n _ cell x
    rw [w,Nat.add_zero]
    exact p.trans (Nat.mul_le_mul_left _ (card_le_card (paidRows_mono ..)))

end NR53.Repair.Actual.Forest.Review

