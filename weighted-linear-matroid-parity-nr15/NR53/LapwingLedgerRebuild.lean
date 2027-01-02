import NR53.LapwingLedgerRates

/-! Bound the rank passes and location arrays by the actual cut count times the old width. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Restore.Pricing
open Branched Branched.Rescan Branched.Restart
open Matrix Finset Skew Skew.Hubs Wedge Front Phys Refill
open scoped Classical symmDiff
open Ledger.Masks Branched.Rescan.Period Branched.Rescan.Period.Bound
open Postorder.Split Contacts.Remap Hidden
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {u N k n r p h : ℕ} {B : Input F} {s : Script}
  {A : Mat F r p} {w : Fin p → ℤ} {J V : Selection p}
  {S : Selection r} {L : Prices r h} {l : Ordinary.Answer}
  {cap age : ℕ}

structure Fit (s : Script) (u N : ℕ) : Prop where
  width : s.width ≤ N
  count : s.count ≤ 200*N
  cuts : s.cuts.1 ≤ 256*u^12

theorem Fit.mask_cost (q : Fit s u N) (a : Scope δ u N) :
    s.1.rankBill ≤ ceiling δ u N := by
  have p := a.scale_pos
  have n := a.size
  have v := q.count
  have w := q.width
  have j := q.cuts
  have f : s.cuts.1+1 ≤ 257*u^12 := by omega
  have g : s.width+2*s.count+2 ≤ 403*N := by omega
  have r := Nat.mul_le_mul f g
  have r' : (↑((s.cuts.1+1)*(s.width+2*s.count+2):ℕ):ℝ) ≤
      (↑(257*u^12*(403*N):ℕ):ℝ) := Nat.cast_le.mpr r
  apply a.approve (m:=257*403) _ (by norm_num) (by norm_num)
  unfold Sheet.rankBill Sheet.rankUnit
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at r'
  refine r'.trans ?_
  have e : ((u^12:ℕ):ℝ)*N ≤ base u N :=
    le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (logFactor_pos _))
  exact le_trans (by apply le_of_eq; ring) (mul_le_mul_of_nonneg_left e (by norm_num : (0:ℝ) ≤ 257*403))

theorem Fit.cell_cost (q : Fit s u N) (a : Scope δ u N) :
    s.usage ≤ ceiling δ u N := by
  have p := a.size
  have v := q.count
  have b : (s.count:ℝ)+1 ≤ 201*(N:ℝ) := by
    exact_mod_cast (by omega : s.count+1 ≤ 201*N)
  have c : (s.cuts.1:ℝ) ≤ 256*((u^12:ℕ):ℝ) := by exact_mod_cast q.cuts
  have d : (s.width:ℝ) ≤ N := Nat.cast_le.mpr q.width
  have e : (logFactor s.count:ℝ) ≤ logFactor (200*N) := Nat.cast_le.mpr (logFactor_mono v)
  have g : (s.cuts.1:ℝ)*s.width*logFactor s.count ≤ 256*base u N := by
    rw [base,← mul_assoc,← mul_assoc]
    gcongr
  apply a.approve (m:=457) _ (by norm_num) (by norm_num)
  unfold Script.usage
  linarith [a.large]

/-! Increase the rectangular product dimensions by fixed factors, including the directory logarithm. -/
theorem Scope.inflated (a : Scope δ u N) {m : ℕ} (b : m ≤ 512*u^12)
    (c : n ≤ 512*N) {t : ℝ} (l : t ≤ 7*(logFactor (200*N):ℝ)) :
    t * WideChoice.tariff (9/4+δ) m n ≤ 700000000000 * entryFee δ u N 15 := by
  have u₀ : (1:ℝ) ≤ logFactor (200*N) := Nat.one_le_cast.mpr (logFactor_pos _)
  have v : t ≤ 7*(logFactor (200*N):ℝ)^2 :=
    l.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ u₀ (by decide)) (by norm_num))
  rw [← plain_rate δ a.pos]
  exact (mul_le_mul v (a.unpack b c) (WideChoice.nonneg ..) (by positivity)).trans
    (by apply le_of_eq; ring)

theorem Fit.post (q : Fit s u N) (a : Scope δ u N) :
    Script.Invoice (9/4+δ) s (ceiling δ u N) := by
  have g := q.cuts
  have w := q.width
  have p := a.scale
  have b : (1:ℝ) ≤ 7*(logFactor (200*N):ℝ) := by
    have x : (1:ℝ) ≤ logFactor (200*N) := Nat.one_le_cast.mpr (logFactor_pos (200*N))
    linarith
  refine ⟨q.mask_cost a,q.cell_cost a,?_⟩
  rw [← one_mul (WideChoice.tariff _ _ _)]
  exact (a.inflated (by omega) (by omega) b).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (by unfold entryFee; positivity))

theorem overhead (c : n ≤ 300*N) :
    (↑(logFactor (2*n)+1:ℕ):ℝ) ≤ 7*(logFactor (200*N):ℝ) := by
  have h := logFactor_scale (by omega : 2*n ≤ 3*(200*N))
  have m := logFactor_pos (200*N)
  exact_mod_cast (show logFactor (2*n)+1 ≤ 7*logFactor (200*N) by omega)

/-! Bound the remapped products and the two tape translations by one opening allowance. -/
theorem Scope.translation_cost (a : Scope δ u N) :
    translation N (200*N) (256*u^12) ≤ 60000 * base u N := by
  have f : ((↑(256*u^12:ℕ):ℝ)+1) ≤ 257*((u^12:ℕ):ℝ) := by
    have := a.scale_pos
    exact_mod_cast (show 256*u^12+1 ≤ 257*u^12 by omega)
  have d : (N:ℝ)+1 ≤ 2*N := by
    have := a.size
    exact_mod_cast (show N+1 ≤ 2*N by omega)
  have e : (N:ℝ)+((200*N:ℕ):ℝ)+1 ≤ 202*N := by
    have := a.size
    exact_mod_cast (show N+200*N+1 ≤ 202*N by omega)
  have g : (N:ℝ)+((200*N:ℕ):ℝ)+1 ≤ 202*N*logFactor (200*N) :=
    e.trans (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr (logFactor_pos _)))
  unfold translation
  calc
    _ ≤ 257*((u^12:ℕ):ℝ)*(2*N*logFactor (200*N)) +
        257*((u^12:ℕ):ℝ)*(202*N*logFactor (200*N)) := by gcongr
    _ = 52428 * base u N := by unfold base; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by unfold base; positivity)

theorem Scope.rebuild (a : Scope δ u N) {x : Branched.Shrink F} {d : Postorder.Split.Table}
    (y : x.rows ≤ u^12) (z : x.width ≤ N) (l : x.count ≤ 200*N) (q : d.1 ≤ 256*u^12) :
    reconstruction (9/4+δ) x d ≤ ceiling δ u N := by
  have g := page_mono a.two y z q
  have v := a.scale
  have w := a.scale_pos
  have c : N+(u^12+256*u^12+1) ≤ 300*N := by omega
  have t := g.trans (a.inflated (by omega) (by omega) (overhead c))
  have m := (translate_mono z l q).trans (a.translation_cost.trans
    (mul_le_mul_of_nonneg_left a.base_fee (by norm_num)))
  unfold reconstruction Runs.Short.cost ceiling
  have pos : 0 ≤ entryFee δ u N 15 := by unfold entryFee; positivity
  linarith

end NR53.Wedge.Spin.Deferred.Ledger.Restore.Pricing
