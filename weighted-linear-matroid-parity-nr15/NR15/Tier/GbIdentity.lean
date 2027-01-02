import NR15.Tier.GaProof
import NR15.Tier.HaInflate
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


theorem line_eq (a : Line op G x) (q : Line op G' x) : G x = G' x := by
  obtain ⟨y,b,p⟩ := a
  obtain ⟨z,d,s⟩ := q
  obtain rfl : y = z := Fin.ext (b.symm.trans d)
  exact funext fun k => (p k).trans (s k).symm

namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem global_rows (iss : Issuer F) (h : HotSolves solver) (s : D.cool j ≠ true)
    (u : Sparse.GaugeAt τ (yp).2 A₀)
    (a : ∀ i, Line (patch).2.2 G i) :
    ∀ i ∈ γ.zone, G i = inflate e A₀ i := by
  obtain ⟨v,_⟩ := f.hot_stored iss h s
  intro i w
  obtain ⟨i,rfl⟩ := f.full.size.subset w
  exact line_eq (a _) (v.lines.line u i)

theorem global_into (q : BasisMove book G) :
    ∀ i j, G i j ≠ 0 → j ∈ γ.zone → i ∈ γ.zone := by
  obtain ⟨_,_,_,u,_⟩ := f.ready.kept
  intro i j t k
  rcases q.group _ _ t with rfl|⟨p,x,y,rfl,rfl⟩
  · exact k
  have s := f.root.pair_set f.ready.layout u.taped.built p
  exact (s _).mp ((s _).mpr k)

theorem untouched (iss : Issuer F) (h : HotSolves solver) (s : D.cool j = true)
    (a : ∀ i, Line (patch).2.2 G i) :
    ∀ i ∈ γ.zone, G i = (1 : Matrix (Fin n) (Fin n) F) i :=
  fun i t => line_eq (a _) (.self (f.hot_idle iss h s _ t).2.2)

theorem indices (d₀ : D.file.rows = d) (s : side = rowBits n D.file.rows) :
    ∀ i, (e i).val < d ↔ i.val < (xp).file.rows := by
  intro i
  have z := congrFun f.bit_local i
  rw [Function.comp_apply,s,rowBits,rowBits,d₀] at z
  exact ⟨fun t => of_decide_eq_true (z.symm.trans (decide_eq_true t)),
    fun t => of_decide_eq_true (z.trans (decide_eq_true t))⟩

end Focus
end NR53.Repair.Actual.Forest.Review
