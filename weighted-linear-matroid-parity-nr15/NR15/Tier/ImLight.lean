import NR15.Tier.VvMount
import NR15.Tier.IeLight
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



open NR53.Repair.Actual.Middle.Veil.Prefixes

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {gate : Set (Fin n) → Bool → Prop}


theorem selected_image {A B : Type} {f : A → B} {i : A} {L : Set A}
    (h : Function.Injective f) : f i ∈ f '' L ↔ i ∈ L :=
  ⟨fun ⟨j,x,q⟩ => h q ▸ x,fun t => ⟨i,t,rfl⟩⟩

def pulled (e : Fin m ↪ Fin n) (gate : Set (Fin n) → Bool → Prop) (L : Set (Fin m)) :=
  gate (e '' L)

theorem balanced_pulled (u : Light.Balanced side gate) (e : Fin m ↪ Fin n) :
    Light.Balanced (side ∘ e) (pulled e gate) := by
  intro L U b c z d h
  refine u _ _ (Set.image_mono z) ?_ h
  intro v p
  obtain ⟨i,j,w,x,y,a,k,q,r⟩ := d v p
  exact ⟨e i,e j,e.injective.ne w,⟨i,x,rfl⟩,⟨j,y,rfl⟩,
    fun m => a ((selected_image e.injective).mp m),
    fun m => k ((selected_image e.injective).mp m),q,r⟩

variable {file : Refill.File F}

theorem credit_pulled (r : NR15.Vote.Extract y file e b) (side : Fin n → Bool)
    (gate : Set (Fin n) → Bool → Prop) (i : Fin m) :
    March.credit y.tape side gate (e i) b file.count =
      amount m file.tape (side ∘ e) (pulled e gate) i := by
  apply sum_congr rfl
  intro k h
  have u : k < file.count := mem_range.mp h
  have t : (file.tape.2.1.2 k).2.2.2.1 = (y.tape.2.1.2 (b+k)).2.2.2.1 := r.clip.time k u
  rw [r.region _ u,selected_image e.injective,r.pin u,t]
  rfl

theorem credit_blank (r : NR15.Vote.Extract y file e b) (side : Fin n → Bool)
    (gate : Set (Fin n) → Bool → Prop) (i : Fin n) (p : i ∉ Set.range e) :
    March.credit y.tape side gate i b file.count = 0 := by
  apply sum_eq_zero
  intro k h
  exact ite_eq_right fun t => p (r.inside k (mem_range.mp h) i t.1)

theorem Focus.colors (f : Focus D book α J side j γ b (D.ids j) e) :
    side ∘ e = rowBits m (xp).file.rows := by
  funext i
  have d := congrFun (f.order.tones f.ready.board) i
  change Branched.signs side (e i) = tones m (xp).file.rows i at d
  cases v₀ : side (e i) <;> cases v₁ : rowBits m (xp).file.rows i <;>
    simp [tones,Branched.signs,v₀,v₁] at d ⊢

end NR53.Repair.Actual.Forest.Review
