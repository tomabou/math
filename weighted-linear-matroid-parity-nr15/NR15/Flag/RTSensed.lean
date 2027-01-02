import NR15.Flag.RTCrowded
import NR15.Flag.RTListen
import NR15.Flag.RTHeard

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



open NR15.Flag.RT


variable {R : Fin n → Fin n → Prop}

theorem at_component {chk : Check F (Fin n)} (t : Root α c γ b) (u : Kept chk r₀ c α π P σ Y A) (v : RawAt α A J) :
    ∃ T B, Kept chk r₀ b γ π P σ T B ∧ RawAt γ B J := by
  induction u with
  | void => cases t
  | pair i j k => cases t; exact ⟨_,_,.pair i j k,v⟩
  | raise y i j k m l x r s a g =>
    cases t;exact ⟨_,_,.raise y i j k m l x r s a g,v⟩
  | merge x y d i j =>
    have b := v.split x.clean.built.operator x.clean.built.confined y.clean.built.confined d
    cases t with
    | left h => exact i h b.1
    | right h => exact j h b.2
  | adjust _ o f g =>
    obtain ⟨T,B,w,z⟩ := g t v
    exact ⟨T,B,.adjust w o (fun _ m => f _ (t.sub m)),z⟩


def Sufficient (D : Data F) (book : Layout p S n) (α : Spin.Structure (Fin n))
    (J : Matrix (Fin n) (Fin n) F) (side : Fin n → Bool) : Prop :=
  ∃ R : Fin n → Fin n → Prop, ∃ P Y A,
    (∀ k b c, R (book.leg (k,b)) (book.leg (k,c))) ∧
    Kept (Listening R (↑(revisedAt n D)) (orderTag n D.file.tape).Known)
      true 0 α (D.old n) P (Branched.signs side) Y A ∧ RawAt α A J

theorem Sufficient.sensed (h : Sufficient D book α J side) :
    Sensed D book α J side := by
  obtain ⟨R,P,Y,A,a,c,w⟩ := h
  intro j b γ m _ e f _ V τ l H z
  obtain ⟨T,B,y,g⟩ := at_component f.root c w
  obtain ⟨_,_,_,_,u⟩ := component f.root (quiet c) w f.ready.layout.closed
  have a₀ (i j : Fin m) (h : Recording.label τ i = Recording.label τ j) : R (e i) (e j) := by
    obtain ⟨s,u⟩ := l.named i
    obtain ⟨t,v⟩ := l.named j
    rw [u,v,(Gauge.names τ i j).mp h]
    exact a _ _ _
  obtain ⟨_,_,l₀,t₀⟩ := f.task
  have t := f.input l₀ t₀
  have size : 0+γ.nodes ≤ (orderTag m (localInput D j).file.tape).count :=
    by rw [Nat.zero_add,← f.count];exact le_rfl
  have odd : ∀ i, Branched.signs side i % 2 = 1 := by
    intro i
    unfold Branched.signs
    split <;> decide
  obtain ⟨η,Q,G,v,k,_,r⟩ := f.clip.listened a₀
    (S':=↑(revisedOn D e)) (fun i => locally_marked i) y f.full.size.subset odd
      (Nat.add_zero _).symm size
  obtain ⟨f₀,_⟩ := entire f.full v
  rw [t.signs] at k
  refine heard (τ:=τ) (y:=(localInput D j).file) k (f.count.trans v.nodes.symm)
    f₀ ?_ ((l.closed v).mpr u) t.cost z
  intro i j h
  rw [g.sub f.full r]

end NR53.Repair.Actual.Forest.Review

