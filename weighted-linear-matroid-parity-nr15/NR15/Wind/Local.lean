import NR15.Wind.Transfer
import NR15.Tier.SrOrder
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
  {r₀ : Bool} {x z : Fin n} {heads : Mem ℕ} {lit : Mem Bool}
variable [NeZero n]
variable {v : Addresses} {w : Mem Bool} {g : Flip.Board F} {side : Fin n → Bool}
  {J : Matrix (Fin n) (Fin n) F}
variable [NeZero m] {r p h : ℕ} {S : Selection r} {V U : Selection p} {book : Layout p S n}
  {τ : Reprice.Task (↥V) m} {w' : Fin p → ℤ} {L : Prices r h} {init : Fin n → ℤ}
  {mates : Mem ℕ}
open Gauge Wedge.Spin.Crop Phys.Uncut Phys.Uncut.Timeline.Track
variable {issuer : Issuer F} {δ : ℝ} {solver : Sparse.Input F → Sparse.Stage F}
  {result : Sparse.Stage F}
variable {D : Data F}

open Branched.Rescan.Renew

open NR15
theorem rated_local {X : Type} [Fintype X] {τ : Reprice.Task X m}
    {η : Spin.Structure (Fin m)} {p' π' : Fin m → ℤ}
    {K C : Matrix (Fin m) (Fin m) F} {M : (Fin m → F) →ₗ[F] (Fin m → F)}
    (v : Sparse.ValidOutput τ y η p' π' K C M result) :
    Vote.Better (page result) m (Glue.order (page result) m) := by
  obtain ⟨κ,π₀,q,G,w,op,h,z,t,rfl⟩ := v.realizes
  obtain ⟨γ,D,R,_,_,_,_,_,_,played,_⟩ := h.pending
  exact Vote.better played (Glue.standard _ _) (fun i _ => ⟨i,rfl⟩) (fun i _ => pad_axis _ _ i)

theorem Focus.local_votes (f : Focus D book α J side j γ b (D.ids j) e)
    (issuer : Issuer F) (g : HotSolves solver) :
    let p := page (solver (localInput D j))
    Vote.Better p m (Glue.order p m) := by
  obtain ⟨_,_,q,t⟩ := f.task
  obtain ⟨_,_,_,h,u⟩ := f.ready.kept
  obtain ⟨_,_,d,r⟩ := f.root.kept h u
  obtain ⟨_,_,_,_,z⟩ := (f.input q t).hot_result issuer g q f.full f.count
    (f.root.close f.ready.layout.closed) r d (Branched.sign_odd _)
  exact rated_local z



end NR53.Repair.Actual.Forest.Review
