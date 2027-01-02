import NR15.Tier.WuRetie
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

theorem between_each (a : Old.Source τ x r β π p init J C W)
    (cost : ∀ i, π i = fees i.val)
    (out : y.tape = Retie.next n x.tape fees) (leaf : ∀ i, π i = y.table.2 i.val)
    (d : k ≤ x.count) :
    ∃ D, Retie.Between (rowBits n x.rows) (x.price n k) (y.price n k)
      (Old.basis n x.tape k) (Old.basis n y.tape k) D := by
  obtain ⟨γ,T,A₀,h⟩ := take_prior a d Contacts.emptyForm
  have q : (orderTag n x.tape).Span 0 x.tape.1 Set.univ := by
    obtain ⟨_,_,_,j,_⟩ := a.book.saved
    have c := j.taped.span
    rw [Nat.zero_add,← a.book.size,a.book.full] at c
    exact c
  have same := h.pairs.charge (s:=tones n x.rows) (fun i _ j _ => a.same _ _)
  obtain ⟨D,b⟩ := retie_prefix (color:=rowBits n x.rows) h.tape q cost h.full same out leaf
  have e : Old.basis n x.tape k = mat A₀ := h.basis
  rw [h.nodes,← e] at b
  exact ⟨_,b⟩

end NR15.Vote
