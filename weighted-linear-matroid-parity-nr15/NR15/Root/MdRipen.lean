import NR15.Root.MdTint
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



/-- Expose all cuts in normalized form, even if the original ordinary
certificate used a single real node for a nontrivial tree. -/
def raw : Spin.Structure (Fin n) → Upper (Fin n)
  | .void => .real .void
  | .pair i j => .real (.pair i j)
  | .merge a b => .merge (raw a) (raw b)
  | .stretchBy l a => .rise l (raw a)

def Ripe : Upper (Fin n) → Prop
  | .real a => a.nodes = 0
  | .merge a b => Ripe a ∧ Ripe b
  | .cut .. => True
  | .rise _ a => Ripe a

theorem raw_ripe (α : Spin.Structure (Fin n)) : Ripe (raw α) := by
  induction α with
  | void | pair => rfl
  | merge _ _ u v => exact ⟨u,v⟩
  | stretchBy _ _ v => exact v

@[simp] theorem raw_full (α : Spin.Structure (Fin n)) : (raw α).full = α := by
  induction α <;> simp_all [raw,Upper.full]

@[simp] theorem raw_zone (α : Spin.Structure (Fin n)) : (raw α).zone = α.zone := by
  simp [Upper.zone]

@[simp] theorem raw_nodes (α : Spin.Structure (Fin n)) : (raw α).nodes = α.nodes := by
  induction α <;> simp_all [raw,Upper.nodes,Spin.Structure.nodes]

theorem raw_ground (α : Spin.Structure (Fin n)) : Entire (raw α) := by
  induction α with
  | void | pair => exact fun _ t => t
  | merge _ _ u v => exact fun i t => (show _ ∨ _ from t).elim (u i) (v i)
  | stretchBy _ _ v => exact v

theorem raw_lasts (α : Spin.Structure (Fin n)) (ρ : Fin n → Fin n) (χ : Fin n → ℤ) :
    (raw α).Lasting ρ χ := by
  induction α with
  | void | pair => trivial
  | merge _ _ u v => exact ⟨u,v⟩
  | stretchBy _ _ v => exact v

theorem raw_labels (h : β.Pairs (Refill.localName θ)) (ρ : Fin n → Fin n) :
    Refill.Labels θ ρ (raw β) := by
  induction β with
  | void | pair => exact h
  | merge _ _ u v => exact ⟨u h.1,v h.2⟩
  | stretchBy _ _ v => exact v h

theorem raw_uniform (h : β.uniform χ) : (raw β).uniform χ := by
  induction β with
  | void | pair => exact h
  | merge _ _ u v => exact ⟨u h.1,v h.2⟩
  | stretchBy _ _ v => exact v h

theorem raw_prices (h : β.EvenFees π) (χ : Fin n → ℤ) :
    (raw β).FitsLeaves π χ := by
  induction β with
  | void | pair => exact h
  | merge _ _ u v => exact ⟨u h.1,v h.2⟩
  | stretchBy _ _ v => exact v h

theorem raw_kept {z : Check F (Fin n)} (h : Kept z r₀ o β π τ χ Q A₀)
    (θ : Fin n → Fin n) : Upper.Kept z r₀ o (raw β) θ π τ χ Q A₀ := by
  induction h with
  | void => exact .real .void
  | pair a b c => exact .real (.pair a b c)
  | merge _ _ d u v => exact .merge u (by rwa [raw_nodes]) (by rwa [raw_zone,raw_zone])
  | raise t a h w g f c u m y z e =>
    exact .raise e a (by rwa [raw_zone]) w g (by rwa [raw_zone]) (by rwa [raw_full])
      (by rwa [raw_zone]) m (by rwa [raw_zone]) (by rwa [raw_zone,raw_nodes])
  | adjust _ odd e x =>
    refine .adjust x odd ?_
    rw [raw_zone]
    exact fun i l => ⟨(e i l).1,(e i l).2.1,(e i l).2.2,rfl⟩

theorem occupied (h : Gather Γ slot time o c d S₀) (r : Ripe d) :
    Ripe c ∧ ∀ g ∈ S₀, Ripe (Γ g) := by
  induction h with
  | plain => exact ⟨r,by simp⟩
  | freeze g a => exact ⟨trivial,by simpa using (show Ripe (Γ g) from r)⟩
  | merge _ _ _ x y =>
    obtain ⟨j,f⟩ := x r.1
    obtain ⟨k,u⟩ := y r.2
    exact ⟨⟨j,k⟩,fun g h => (mem_union.mp h).elim (f g) (u g)⟩
  | rise _ _ u => exact u r

end NR53.Wedge.Spin.Deferred.Nested
