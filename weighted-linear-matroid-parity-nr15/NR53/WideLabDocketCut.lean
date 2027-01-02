import NR53.WideLabDocketTop

/-! The additional cut-pivot covector and the time label agree on the last request in each lower packet. -/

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

theorem Registered.cut_answers (g : V) :
    Ledger.Tick z₃ B.sockets l₁ H (sessionAt n₀ m c₀ c₁ x y) (n₀.grade r p) Δ
      (inset Γ (x₁.door ∘ B.rank) B.rank) (restoredTime n₀ j₁) g := by
  let t := base g + (γ g).nodes
  have b : t ∈ Agenda.packet γ base g := mem_packet.mpr ⟨Nat.le_add_right _ _,le_rfl⟩
  have z : displace x₁ (κ.1+t) =
      inset Γ (x₁.door ∘ B.rank) B.rank g + (Γ g).nodes := by
    rw [v.maps.files.below b,(remap_position z₃ _).2,(z₃.shape g).nodes]
    simp [t,port]
  unfold Ledger.Tick
  dsimp only
  rw [← z]
  obtain ⟨h,q,w,l,g₀⟩ := v.toAmend.tick z₃ g
  refine v.high.ask (v.maps.prepare v.prepared v.earlier v.high.exactMap x)
    v.maps.axis v.all v.active h q ?_ (v.steps.large _ h _ ?_) w l g₀
  · intro i
    change masks (sheet n₀.raw n₀.raw.plan) (displace x₁ (κ.1+t)) i.val = true ↔ i ∈ (Γ g).zone
    rw [v.maps.inside.read h (i.isLt.trans_eq v.maps.width),v.maps.base_at b,z₃.zone,
      Pack.Strip.mask,v.maps.lower.flags]
    exact v.maps.tail g (e i)
  intro i
  obtain ⟨_,f,_,b₀,_⟩ := v.base_at b
  change rise n₀ _ (displace x₁ (κ.1+t)) i.val = _
  rw [rise,f,ite_eq_right (by decide),v.maps.link,b₀,Base.rank,v.close.addr (B.mem g),
    pins,(z₃.both g).pin,charge_one]
  by_cases h : i = (δ₀ g).pin
  · rw [h,ite_eq_left rfl,ite_eq_left rfl]
  have q : (e i).val ≠ (e (δ₀ g).pin).val := fun y => h (e.injective (Fin.ext y))
  rw [ite_eq_right q,ite_eq_right h]

end NR53.Wedge.Spin.Deferred.Ledger.Masks
