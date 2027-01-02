import NR15.Tier.SrTransfer

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Dual.Terminal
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



def archiveRoom (n : ℕ) := n*((4*n+2)*((n+1)*n+n))

theorem archive_log (n : ℕ) : logFactor (archiveRoom n) ≤ 12*logFactor n := by
  have h : archiveRoom n + 2 ≤ (n+2)^6 := by
    unfold archiveRoom
    nlinarith [Nat.zero_le (n^6),Nat.zero_le (n^5),Nat.zero_le (n^4),Nat.zero_le (n^3),
      Nat.zero_le (n^2)]
  have p : n+2 < 2^(logFactor n+1) := Nat.lt_pow_succ_log_self (by decide) _
  have t := Nat.pow_lt_pow_left p (by decide : (6:ℕ) ≠ 0)
  rw [← pow_mul] at t
  have m : logFactor (archiveRoom n) < (logFactor n+1)*6 :=
    Nat.log_lt_of_lt_pow (by omega) (h.trans_lt t)
  have := logFactor_pos n
  omega

structure Quota (n a : ℕ) (z : Cabinet F) : Prop where
  funds : Collect.funds n (Roll.layer z) ≤ (32*a+17)*n
  height : Roll.depth (Roll.layer z) ≤ archiveRoom n

theorem quota {m : ℕ} (e : Scale n a m z) (u : a ≤ n) (v : m ≤ 4*a+2) :
    Quota n a z := by
  refine ⟨(funds_runs _ _).trans ?_,?_⟩
  · have p := e.runs.trans (Nat.mul_le_mul_right (8*n) v)
    exact (Nat.add_le_add_right p n).trans_eq (by ring)
  rw [Roll.depth,totalN,show (Roll.layer z).1.1.1 = n from e.width]
  have c (i : Fin n) (_ : i ∈ univ) :
      ((Roll.layer z).2.2 i.val).2.1 ≤ (4*n+2)*((n+1)*n+n) :=
    (e.top i).trans (Nat.mul_le_mul_right _ (by omega))
  exact (sum_le_sum c).trans_eq (by simp [archiveRoom])

theorem Quota.actors (g : Quota n a z) (s : Source n a z) :
    (Rapid.extract (Roll.layer z)).1 ≤ 12*(32*a+17)*n*logFactor n := by
  have e := s.rapid.cost (Roll.depth (Roll.layer z)+1) (Collect.start (Roll.layer z))
  have b := (logFactor_mono g.height).trans (archive_log n)
  have f : Rapid.units n (Roll.layer z) ≤ 12*(32*a+17)*n*logFactor n :=
    (min_le_right _ _).trans ((Nat.mul_le_mul g.funds b).trans_eq (by ring))
  exact e.1.trans ((zero_add _).trans_le f)

theorem Quota.packed (g : Quota n a z) (s : Source n a z) :
    (Reduce.pack n (record (Uncut.thin z))).1 ≤ 12*(32*a+17)*n*logFactor n := by
  rw [show record (Uncut.thin z) = Collect.extract (Roll.layer z) from
    strip_extract (Roll.layer z),← s.rapid.same]
  exact (Reduce.count _ _).trans (g.actors s)

theorem Quota.events (g : Quota n a z) (s : Source n a z) (u : a ≤ n) :
    eventCount (Roll.layer z) ≤ n*(2*a+2) + 2*(12*(32*a+17)*n*logFactor n) := by
  have x : Organized (Bands.colors n (Retie.lit n a)) (Collect.extract (Roll.layer z)) := by
    rw [Retie.lit_bits]
    exact s.organized
  have b := Traffic.total_events (lit:=Retie.lit n a) s.rapid x
  rw [row_count u] at b
  rw [eventCount,s.rapid.size]
  exact b.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (g.actors s)) _)



end NR15.Small.Screen.Dual.Terminal

