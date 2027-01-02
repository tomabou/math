import NR15.Root.MdWoven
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

theorem covers_low (q : o ∈ Agenda.packet (skeleton Γ) base g) :
    arm n low o ⊆ B.area g := by
  intro i h
  change i ∈ Old.area n low.tape o at h
  rw [w.belowArea q,w.zones _ (w.base_at q).1] at h
  exact w.maps.base_inside q h

theorem enclosed (q : o ∈ Agenda.packet (skeleton Γ) base g) : arm n low o ⊆ c.hidden :=
  fun _ h => (w.maps.sync.hidden _).mpr ⟨g,w.covers_low q h⟩

theorem leg_of_meet (q : o ∈ Agenda.packet (skeleton Γ) base g)
    (b : t < low.count) (h : ¬Disjoint (arm n low t) (arm n low o)) :
    t ∈ Agenda.packet (skeleton Γ) base g := by
  obtain ⟨p,y⟩ := w.maps.files.seen t b
  have a := mem_packet.mpr (((w.maps.files.ends p).2 t b).mp y)
  obtain ⟨i,d,e⟩ := Set.not_disjoint_iff.mp h
  by_cases k : p = g
  · exact k ▸ a
  exact (Set.disjoint_left.mp (B.apart _ _ k) (w.covers_low a d) (w.covers_low q e)).elim

theorem cross_before (q : o ∈ Agenda.packet (skeleton Γ) base g)
    (b : t < src.count) (h : ¬Disjoint (arm n src t) (arm n low o)) :
    displace x₁ (src.count+o) < displace x₁ t := by
  obtain ⟨i,d,e⟩ := Set.not_disjoint_iff.mp h
  change i ∈ Old.area n src.tape t at d
  rw [w.top_area b,w.zones _ (w.top b).1] at d
  change i ∈ Old.area n low.tape o at e
  rw [w.belowArea q,w.zones _ (w.base_at q).1] at e
  exact (w.maps.cross (i:=i) q b e d).1

theorem located (b : t < dst.count) :
    (∃ i < src.count, t = displace x₁ i ∧ arm n dst t = arm n src i) ∨
      ∃ g i, i ∈ Agenda.packet (skeleton Γ) base g ∧ t = displace x₁ (src.count+i) ∧
        arm n dst t = arm n low i := by
  have d : dst.count = n₀.raw.count := w.front
  rcases w.maps.cases_slot (b.trans_eq d) with ⟨i,a,rfl⟩|⟨g,i,a,rfl⟩
  · exact .inl ⟨i,a,rfl,(w.top_area a).symm⟩
  exact .inr ⟨g,i,a,rfl,(w.belowArea a).symm⟩

theorem higher (b : t < src.count) (d : l < src.count) :
    displace x₁ t < displace x₁ l ↔ t < l := by
  rw [w.maps.files.above b,w.maps.files.above d]
  exact (Agenda.strict (skeleton Γ) _).lt_iff_lt

theorem lower (b : t ∈ Agenda.packet (skeleton Γ) base g)
    (d : l ∈ Agenda.packet (skeleton Γ) base g) :
    displace x₁ (src.count+t) < displace x₁ (src.count+l) ↔ t < l := by
  change displace _ (src.tape.1+t) < displace _ (src.tape.1+l) ↔ _
  rw [w.maps.files.below b,w.maps.files.below d]
  have := (mem_packet.mp b).1
  have := (mem_packet.mp d).1
  omega

end Colors
end NR53.Wedge.Spin.Deferred.Nested
