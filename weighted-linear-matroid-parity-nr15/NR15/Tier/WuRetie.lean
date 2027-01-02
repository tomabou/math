import NR15.Tier.SwPrior
import NR53.TieLabExchange
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Vote
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m l : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ init : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {x y : Refill.File F} {L : Set (Fin n)}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Retie NR15.Radius
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}
set_option maxHeartbeats 1500000

/-- Empty exchange carries every old prefix to the new prefix.
We apply the zero form to the cut, since the input at an empty exchange
uses no entries of the ambient skew matrix. -/
theorem retie_prefix (h : Kept (orderTag n κ).Known r 0 β π p (Branched.signs color) T A₀)
    (shape : (orderTag n κ).Span 0 κ.1 Set.univ)
    (cost : ∀ i, π i = fees i.val) (full : β.zone = Set.univ)
    (same : β.uniform (Branched.signs color))
    (out : y.tape = Retie.next n κ fees) (leaf : ∀ i, π i = y.table.2 i.val) :
    ∃ D, Retie.Between color p (y.price n β.nodes) (mat A₀) (Old.basis n y.tape β.nodes) D := by
  let z := Retie.job n κ fees
  let e : Fin n ≃ Fin z.width := Equiv.refl _
  let A : Form F (Fin n → F) := Contacts.emptyForm
  have b : Postorder.Readable z e π ∅ (forestForm A A₀) :=
    ⟨fun i => (cost i).symm,fun _ => iff_of_false Bool.false_ne_true id,fun _ u => u.elim⟩
  have c : (z.archive e).Span 0 z.count Set.univ := shape
  have d : z.shape.Sound := Postorder.sound c
  have f := h.prepare (A:=A) (fun _ _ _ => rfl) (b.feed d)
  have legal : Wedge.Legal p (Branched.signs color) A := fun _ _ x => (x rfl).elim
  obtain ⟨q,Q,B,H,D,y₀,l,t,_,_⟩ := Retie.move f full (b.initial β.zone) legal
  obtain ⟨Q',A',g,v,_⟩ := tidy t (Retie.sign_odd _) same l
  have b' : Kept (orderTag n y.tape).Known true 0 β π q (Branched.signs color) Q' A' := by
    rw [out]
    exact Postorder.Job.again g
  have p' : y.price n β.nodes = q := by
    rw [← Nat.zero_add β.nodes]
    exact funext fun i => previous b'.taped (by intro k u;omega) (fun i _ => leaf i) i
      (by rw [full];exact Set.mem_univ _)
  have j' : Old.basis n y.tape β.nodes = mat A' := by
    rw [← Nat.zero_add β.nodes,under b'.taped];rfl
  rw [p',j',v]
  exact ⟨_,y₀⟩

end NR15.Vote
