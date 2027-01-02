import NR15.Root.MdPhase
import NR15.Root.MdStrands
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
  {lₗ : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w₀ : Fin p → ℤ} {L : Prices r h}


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda Pack

open NR15.Laurel NR15.Root.Migrate
variable {src dst low : Refill.File F} {t l : ℕ}

namespace Colors
variable (w : Colors n₀ x₁ f j B D base Γ src.tape low.tape dst.tape Δ s' c ρ π π₀ H u σ)
include w

open NR15.Height NR15.Root.Phase NR15.Tier.Track NR15.Root.Slice Cut
local notation "α₀" => (orderTag n src.tape)
local notation "β₀" => (orderTag n low.tape)
local notation "γ₀" => (orderTag n dst.tape)
local notation "β₁" => (NR15.Root.Phase.shifted (β₀) π₀ Δ)
local notation "d₁" => (fun o => displace x₁ (src.count + o))
local notation "rt" => (base g+Spin.Structure.nodes (skeleton Γ g))

theorem lift_edge (q : o ∈ Agenda.packet (skeleton Γ) base g)
    (a : o < rt) (e : NR15.Height.Edge (γ₀) (d₁ o) t) :
    ∃ l, NR15.Height.Edge (β₁) o l ∧ d₁ l = t := by
  obtain ⟨i,p,s,b,m,f⟩ := e
  have p' : i ∈ arm n low o := by
    change i ∈ Old.area n low.tape o
    rw [w.belowArea q];exact p
  have s' : d₁ o < t := s
  have r : rt ∈ Agenda.packet (skeleton Γ) base g :=
    mem_packet.mpr ⟨Nat.le_add_right _ _,le_rfl⟩
  have h : i ∈ arm n low rt := (w.maps.tail g i).mpr (w.covers_low q p')
  have before : t ≤ d₁ rt := by
    by_contra! g₀
    apply f _ ((w.lower q r).mpr a) g₀
    change i ∈ Old.area n dst.tape (displace _ (src.tape.1+_))
    rw [← w.belowArea r];exact h
  change i ∈ arm n dst t at m
  rcases w.located b with ⟨l,u,rfl,z⟩|⟨g',l,u,rfl,z⟩
  · rw [z] at m
    exact (not_lt_of_ge before (w.cross_before r u (Set.not_disjoint_iff.mpr ⟨i,m,h⟩))).elim
  rw [z] at m
  have v := w.leg_of_meet q (w.maps.leg u) (Set.not_disjoint_iff.mpr ⟨i,m,p'⟩)
  refine ⟨l,⟨i,p',(w.lower q v).mp s',w.maps.leg v,m,?_⟩,rfl⟩
  intro k a₁ b₁ x
  have d : k ∈ Agenda.packet (skeleton Γ) base g :=
    mem_packet.mpr ⟨(mem_packet.mp q).1.trans (Nat.le_of_succ_le a₁),
      b₁.le.trans (mem_packet.mp v).2⟩
  apply f _ ((w.lower q d).mpr a₁) ((w.lower d v).mpr b₁)
  change i ∈ Old.area n dst.tape (displace _ (src.tape.1+_))
  rw [← w.belowArea d];exact x

end Colors
end NR53.Wedge.Spin.Deferred.Nested
