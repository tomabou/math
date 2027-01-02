import NR15.Tier.GbIdentity
import NR15.Tier.HeMap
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


namespace Focus
variable (f : Focus D book α J side j γ b (D.ids j) e)
include f

theorem map_old (u : Glue.RowFirst n D.lit) :
    Mapped e D.file.tape b (xp).file.tape := by
  have s : StrictMono e := Glue.ranked_order u D.width f.ready.width f.order
  refine ⟨fun _ h => (f.extracted s).pin h,fun _ h => f.region _ h,
    fun _ h i => (f.clip.row _ h i).symm,?_⟩
  intro k h i w
  obtain ⟨_,_,_,p,_⟩ := f.ready.kept
  obtain ⟨_,_,g⟩ := f.root.tape p
  have a : k < γ.nodes := h.trans_eq f.count
  obtain ⟨_,_,_,_,r⟩ := g.taped.colors (Nat.le_add_right _ k) (Nat.add_lt_add_left a b)
  exact f.full.size.subset (r i w).1

theorem map_new (iss : Issuer F) (h : HotSolves solver) (s : D.cool j ≠ true)
    (d : Sparse.Listed m (xp).file.rows (yp).1.1.1 (yp).1.1.2) :
    Mapped e (patch).1.1 (newAt) (page (yp)).tape := by
  obtain ⟨q,_⟩ := f.hot_stored iss h s
  refine ⟨?_,?_,?_,?_⟩
  · intro k a
    have g := q.tape.pin k a (Old.pin m (page (yp)).tape k) (d.pivot k a)
    change ((patch).1.1.2.1.2 (newAt+k)).1 = (e (Old.pin m (page (yp)).tape k)).val at g
    rw [Old.pin];simp [g]
  · intro k a
    ext i
    constructor
    · intro w
      obtain ⟨i,rfl⟩ := q.tape.internal k a i w
      exact ⟨_,(q.tape.area _ a _).mp w,rfl⟩
    rintro ⟨i,r,rfl⟩
    exact (q.tape.area _ a _).mpr r
  · intro k a i
    rw [q.tape.row k a,Back.on_image];rfl
  intro k a i w
  rw [q.tape.row k a] at w
  exact Classical.byContradiction fun d => w (Back.outside _ _ _ d)

end Focus
end NR53.Repair.Actual.Forest.Review
