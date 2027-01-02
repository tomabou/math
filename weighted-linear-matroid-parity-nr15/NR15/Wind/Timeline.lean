import NR15.Wind.Chronology
import NR15.Wind.Screen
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



namespace Prepared
variable (t : Prepared D book α J side)
include t

theorem timeline (iss : Issuer F) (u : Glue.RowFirst n D.lit) (h : HotSolves solver)
    (s : side = rowBits n D.file.rows) (w : Normal n D.file)
    (d₀ : Tinted n D.file.rows D.file.tape D.runs)
    (q : ∀ i, D.start n i ≤ D.old n i + 8) :
    let E := hot_nextPage n solver D
    NR15.Cedar.Legal n E.tape → ∀ o < E.count, NR15.Pine.Earlier n E.tape (Old.area n E.tape o) E.count := by
  intro E law

  intro o v u₀ k l c g₀ g₁ lt a₀ a₁
  obtain ⟨x,m,_⟩ := law.named _ (g₀.bound.trans_le c)
  obtain ⟨y,p,_⟩ := law.named _ (g₁.bound.trans_le c)
  obtain ⟨γ,b,r,z,a,g,rfl⟩ := t.locate_slot (solver:=solver) v
  obtain ⟨γ₀,b₀,r₀,_,a',g',rfl⟩ := t.locate_slot (solver:=solver) (g₀.bound.trans_le c)
  obtain ⟨γ₁,b₁,r₁,_,a'',g'',rfl⟩ := t.locate_slot (solver:=solver) (g₁.bound.trans_le c)
  obtain ⟨rfl,rfl⟩ := r.unique_axis t.tagged.apart r₀ (t.hot_new_part iss h r g x (a₀ m))
    (t.hot_new_part iss h r₀ g' x m)
  obtain ⟨rfl,rfl⟩ := r.unique_axis t.tagged.apart r₁ (t.hot_new_part iss h r g y (a₁ p))
    (t.hot_new_part iss h r₁ g'' y p)
  obtain ⟨j,_,f⟩ := t.at_root r z
  let : NeZero (D.ids j).1.1 := ⟨f.nonempty.ne'⟩
  exact f.chronology iss u h s w d₀ q law a' a'' (Nat.lt_of_add_lt_add_left lt) g''
    ⟨lt.trans (Nat.lt_succ_self _),fun i e₀ e₁ => g₀.end_at i e₀ (e₁.trans_le g₁.bound)⟩

end Prepared

end NR53.Repair.Actual.Forest.Review
