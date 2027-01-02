import NR15.Root.MdFolioMap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
open scoped symmDiff
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F


variable {κ : Archive F (Fin n)} {o : ℕ}


open scoped Classical
variable {slot : V → ℕ} {time : V → ℤ}



variable {cards : V → Ticket F n} {a₀ : Ticket F n}
variable {O : V → FamilyOut F (Fin n)}


variable {μ : Archive F (Fin n)} {f : ℕ → ℕ} {i : ℕ}



variable {start : V → ℕ} {C : Matrix (Fin n) (Fin n) F}


variable {J : Set (Fin n)}
open Replace.Adaptive

open Agenda
variable [NeZero n] {ω κ₁ : Replace.Packet F} {log : Binder F}
  {x : Folio F} {j t : ℕ} {bits : Fin n → Bool} {Δ : Finset (Fin n)}
local notation "emb" => Function.Embedding.refl (Fin n)


abbrev TagBase (F : Type) := Mem ℕ × Replace.Packet F
def TagBase.form (q : TagBase F) (i : ℕ) : ℤ := (q.2.2.1.2 (q.1 i)).2.2.1
def TagBase.Encodes (q : TagBase F) (B : Base V n) :=
  ∀ g, q.form (B.axis g).val = B.price g (B.axis g)

def hours (n : ℕ) (q : TagBase F) (fee : Mem ℤ) (owner : Mem ℕ) : Mem ℕ :=
  tab 0 n fun i =>
    ((if owner i = i then fee i else -fee i) - q.form i).toNat

theorem time_at {q : TagBase F} {fee : Mem ℤ} {own : Mem ℕ}
    (c₀ : q.Encodes B) (h : Synced emb B D c ρ π χ) (s : c.Separate)
    (p : ∀ i : Fin n, fee i.val = π i) (o : ∀ i ∈ c.hidden, own i.val = (ρ i).val)
    (m : c.Site l β) (e : B.axis g ∈ β.zone) (v : 0 < l) :
    (hours n q fee own (B.axis g).val : ℤ) = l := by
  obtain ⟨t,α,f,z⟩ := h.hit g
  have y := (z.zone (B.axis g)).mp (B.mem g)
  obtain ⟨rfl,rfl⟩ := Ledger.site_unique s m f e y
  have a : ρ (B.axis g) = (D g).pin := z.pin _ e
  have b : π (B.axis g) = stretch (edge (B.axis g) (D g).pin (B.price g)) (D g).pin l
      (B.axis g) := z.fee _ e
  rw [hours,tab_in _ _ (B.axis g).isLt,o _ (m.below e),p,a,c₀,b]
  by_cases q : (D g).pin = B.axis g
  · rw [q,ite_eq_left rfl,edge_self,stretch,ite_eq_left rfl]
    omega
  rw [ite_eq_right (mt Fin.ext q),stretch,ite_eq_right q]
  rw [edge,switch,ite_eq_right (Ne.symm q),switch,ite_eq_left rfl]
  omega

namespace Cut.Lens
variable {z : Lens F} {I : Finset ℕ} {r : Size} {tickets : vertices I → Ticket F n}

theorem Ready.encodes (e : Ready z r c d I θ π τ Q A₀)
    (u : loaded z r c d I θ π τ Q A₀ tickets) :
    TagBase.Encodes (z.cover r,z.tape) u.ledger := by
  intro g
  have h : z.cover r (tickets g).axis.val = g.val := (e.hit g.property (tickets g).axis).mpr
    (u.records g).pin
  have y := (u.layout.every (mem_univ g)).1
  rw [zero_add] at y
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,f,_⟩ := u.records g
  have a := f.base
  rw [Nat.sub_add_cancel y] at a
  change (z.tape.2.1.2 (z.cover r (tickets g).axis.val)).2.2.1 = _
  rw [h]
  exact a

end Cut.Lens
end NR53.Wedge.Spin.Deferred.Nested
