import NR15.Flag.RatesToll
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
noncomputable section
namespace NR15.Stairs.Lift
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Nested.Cut NR53.Wedge.Spin.Deferred.Ledger
open NR15 NR15.Root NR15.Root.Cargo NR15.Root.Mid NR15.Flag.StaticCost
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express.Ledger (L rich logarithm)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {Λ : ι → ℝ} {δ : ℝ}
    {n p r d N H a b M m t B v x : ℕ}


theorem rows (y : Mem Bool) (n : ℕ) : (enumerate y n).1 ≤ Compact.Size y n := by
  have h := enumerate_spec y n
  rw [← card_range (enumerate y n).1]
  apply card_le_card_of_injOn (enumerate y n).2
  · intro j w
    exact mem_filter.mpr ⟨mem_range.mpr (h.valid _ (mem_range.mp w)).1,(h.valid _ (mem_range.mp w)).2⟩
  intro i hi j hj
  exact h.inject i (mem_range.mp hi) j (mem_range.mp hj)

theorem total (dt : 0 < δ) (sh : Shape N H M) :
    16*((N:ℝ)*H^2*L N) ≤ envelope δ N H M B 0 :=
  (allot (mul_le_mul_of_nonneg_left (sh.series dt) (show (0:ℝ) ≤ 16 by norm_num))
    (by norm_num)).trans (sh.envelope_base dt)

theorem loose (dt : 0 < δ) (sh : Shape N H M) :
    16*((N:ℝ)*H^2) ≤ envelope δ N H M B 0 :=
  le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) (rich N))
    (by norm_num)) (total dt sh)

theorem base (dt : 0 < δ) (sh : Shape N H M) :
    (N:ℝ)*(H*H:ℝ) ≤ envelope δ N H M B 0 := by
  rw [←sq]
  exact (le_mul_of_one_le_left (by positivity) (show (1:ℝ) ≤ 16 by norm_num)).trans (loose dt sh)

theorem feeSmall (dt : 0 < δ) (sh : Shape N H M) (hm : 1 ≤ m) (hm₁ : m ≤ M) :
    Tilt.idleFee δ N H m ≤ envelope δ N H M B 0 :=
  (Shape.envelope_idle (M:=m) ⟨sh.large,sh.room,hm⟩ dt).trans
    (envelope_mono dt hm₁ le_rfl le_rfl)

theorem room (dt : 0 < δ) (sh : Shape N H M) (u : n ≤ N) (w : v ≤ H*H) :
    Match.Room n v (envelope δ N H M B 0) := by
  have a : (n:ℝ) ≤ N := by exact_mod_cast u
  have b : (v:ℝ) ≤ H*H := by exact_mod_cast w
  have c := (sh.bounds dt).width.trans (sh.envelope_base (B:=B) (k:=0) dt)
  exact ⟨a.trans c, (Nat.cast_le.mpr (w.trans sh.room)).trans c,
    mul_comm (v:ℝ) n ▸ (mul_le_mul a b (by positivity) (by positivity)).trans (base dt sh)⟩

end NR15.Stairs.Lift

