import NR15.Wind.Chronicle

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



namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem chronology (iss : Issuer F) (u : Glue.RowFirst n D.lit) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8)
    (law : NR15.Cedar.Legal n (hot_nextPage n solver D).tape) :
    Glue.First n (hot_nextPage n solver D) (hot_shift solver D b)
      (offsetSize (hot_shift solver D) b γ) := by
  by_cases c₀ : D.cool j = true
  · have z := f.hot_cover (solver:=solver)
    rw [f.hot_large c₀] at z
    rw [f.hot_length,f.hot_large c₀,f.copied.2]
    have r := f.ready.old_part f.root
    exact Glue.first (a:=b) (fun _ y => Glue.copy_step r (z.copy f.copied.1) y)
      (by rintro _ _ _ _ ⟨rfl,_⟩ ⟨rfl,_⟩ t;exact t) w.sorted law
  obtain ⟨r,e₀⟩ := f.hot_stored iss h c₀
  rw [e₀]
  have z := f.normalized u h s w d₀ q
  refine Glue.first (x:=page (solver (localInput D j))) (a:=0) (R:=fun i j => e i = j)
    ?_ ?_ z.sorted law
  · intro k v
    rw [Nat.zero_add]
    exact Glue.pushed_step r.tape v ((f.hot_trace iss h).2.pins k v)
  rintro _ _ _ _ rfl rfl p
  exact (Glue.ranked_order u D.width f.ready.width f.order) p

end Focus

end NR53.Repair.Actual.Forest.Review
