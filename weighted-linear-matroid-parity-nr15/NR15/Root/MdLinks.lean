import NR15.Root.MdBottom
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


def openSlots (n : ℕ) [NeZero n] (src : Refill.File F) (c : Upper (Fin n)) : Set ℕ :=
  {o | o < src.count ∧ Disjoint (arm n src o) c.hidden}

def quietSlots (n : ℕ) [NeZero n] (low : Refill.File F) (g : V)
    (Γ : V → Upper (Fin n)) (base : V → ℕ) (Δ : Set (Fin n)) : Set ℕ :=
  {o | base g ≤ o ∧ o < base g + (skeleton Γ g).nodes ∧ Disjoint (arm n low o) Δ}

theorem above_link (u₀ : NestedFile n src) :
    NR15.Root.Migrate.Link src dst n (displace x₁) (openSlots n src c) := by
  have m : dst.count = n₀.raw.count := w.front
  refine ⟨fun _ h => h.1,fun _ h => (w.top h.1).1.trans_eq m.symm,?_,?_,?_⟩
  · rintro a ⟨b,d⟩ i l h
    exact ⟨⟨l.trans b,Disjoint.mono_left (u₀ i _ l b h) d⟩,(w.higher (l.trans b) b).mpr l⟩
  · rintro a ⟨b,d⟩ i z l t _ _
    exact (w.higher (l.trans (t.trans b)) (t.trans b)).mpr l
  rintro a ⟨b,d⟩ i l t
  rcases w.located (l.trans ((w.top b).1.trans_eq m.symm)) with
    ⟨z,h,rfl,e⟩|⟨g,z,h,rfl,e⟩
  · exact ⟨z,(w.higher h b).mp l,e ▸ t,rfl⟩
  exact (t (e.symm ▸ Disjoint.mono_left (w.enclosed h) d.symm)).elim

theorem below_link (g : V) (u₀ : NestedFile n low) :
    NR15.Root.Migrate.Link low dst n (fun o => displace x₁ (src.count+o)) (quietSlots n low g Γ base (↑Δ)) := by
  have m : dst.count = n₀.raw.count := w.front
  have part (k) (h : k ∈ quietSlots n low g Γ base (↑Δ)) :
      k ∈ Agenda.packet (skeleton Γ) base g := mem_packet.mpr ⟨h.1,h.2.1.le⟩
  have prior (k) (p : k ∈ quietSlots n low g Γ base (↑Δ)) (i) (l : i < k)
      (h : ¬Disjoint (arm n low i) (arm n low k)) := w.leg_of_meet (part _ p)
        (l.trans (w.maps.leg (part _ p))) h
  refine ⟨fun k h => w.maps.leg (part k h),
    fun k h => (w.base_at (part k h)).1.trans_eq m.symm,?_,?_,?_⟩
  · intro k p i l h
    have v := prior _ p _ l h
    exact ⟨⟨(mem_packet.mp v).1,l.trans p.2.1,Disjoint.mono_left
      (u₀ i _ l (w.maps.leg (part k p)) h) p.2.2⟩,(w.lower v (part k p)).mpr l⟩
  · intro k p i z l t e f
    exact (w.lower (prior _ p _ (l.trans t) e) (prior _ p _ t f)).mpr l
  intro k p i l t
  rcases w.located (l.trans ((w.base_at (part k p)).1.trans_eq m.symm)) with
    ⟨z,h,rfl,e⟩|⟨g',z,h,rfl,e⟩
  · rw [e] at t
    exact (not_lt_of_ge l.le (w.cross_before (part _ p) h t)).elim
  rw [e] at t
  have v := w.leg_of_meet (part k p) (w.maps.leg h) t
  exact ⟨z,(w.lower v (part _ p)).mp l,t,rfl⟩

end Colors
end NR53.Wedge.Spin.Deferred.Nested
