import NR53.WideLabDocketTop

/-! Queries below a cut stay entirely inside the old support and use the old block directly. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o p r q i : ℕ} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut

variable {z : Sheet}

variable {a₀ : Raw}

open Agenda Pack

open Replace.Adaptive
variable {s : Script} {x y : Grid F}

variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}

variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin n → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V n}

variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F n} {π₁ : Fin m → ℤ}
open Columns

variable {γ : V → Spin.Structure (Fin n)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}

variable {g₁ g₂ : V} {h₁ : ℕ}

open Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}

variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}

variable {v₀ v₁ : Extension F}

variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}

open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f₀ : Module.Dual F (Fin m → F)}

variable {w₁ d₁ t₁ : ℤ}

open Branched
variable {d₀ : Desk F} {a₁ : Agenda.Plan} {σ : Fin m → Bool}
  {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Recover.Tagged F (Fin n) (Fin p₁)}
  {Γ : V → Spin.Structure (Fin m)} {δ₀ : V → Act F m}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}

variable {n₀ : Notice F}

open Postorder.Split.Pages

variable {u₂ u₃ : Stubs F}

variable {rol : ℕ → Grid F → Grid F}
  {A₀ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {C : Matrix (Fin n) (Fin n) F}

variable (v : Registered n₀ x₁ r p e B j₁ γ base κ ω Δ x₀ D ρ π₁ H k σ ξ U₁
    l₁ Z₀ H₀ c₀ c₁ x y)
  (z₃ : Shelved e B D P τ₀ ξ γ U₁ j₁ δ₀ Γ U₀)
include v

theorem Registered.strict (u : base g₁ ≤ o) (f : o < base g₁ + (γ g₁).nodes) :
    LowerRequest e (orderTag n ω) ξ B.side H₀ (sessionAt n₀ m c₀ c₁ x y)
      (n₀.grade r p) Δ o (displace x₁ (κ.1+o)) := by
  have b := mem_packet.mpr ⟨u,f.le⟩
  obtain ⟨h,q,l,w⟩ := v.toAmend.strict u f
  obtain ⟨_,j₀,t₀,_,_⟩ := v.base_at b
  have z (i : Fin m) : n₀.raw.bit (displace x₁ (κ.1+o)) i.val = true ↔
      (orderTag n ω).zone o (e i) := by
    rw [v.maps.base_at b,Pack.Strip.mask,v.maps.lower.flags]
    rfl
  refine v.low.ask (v.maps.prepare v.prepared v.earlier v.low.exactMap y)
    h q ?_ l ?_ ?_
  · intro i
    change masks (sheet n₀.raw n₀.raw.plan) _ i.val = true ↔ (orderTag _ ω).zone o (e i)
    rw [v.maps.inside.read h (i.isLt.trans_eq v.maps.width)]
    exact z i
  · intro f g
    apply v.steps.small _ h j₀
    intro i
    simp only [logical,descend,t₀,v.maps.link,archiveRow]
    exact g i
  intro Z n z₀
  have d : Exactly Δ (Group m (n₀.raw.bit (displace x₁ (κ.1+o)))) Z :=
    fun i => (z₀ i).trans (and_congr (z i).symm Iff.rfl)
  obtain ⟨a,e⟩ := w Z n d
  refine ⟨a,?_⟩
  intro j t
  change (ω.2.1.2 o).1 = j.val at t
  rw [e,t,v.maps.side]
  simp [Notice.signAt,tones,Branched.signs,Branched.rowBits]

end NR53.Wedge.Spin.Deferred.Ledger.Masks
