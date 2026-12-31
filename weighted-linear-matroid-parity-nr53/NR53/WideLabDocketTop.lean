import NR53.WideLabDocketModel

/-! High requests at all logical slots, reconstructed from their paid endpoints. -/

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

theorem Registered.matched :
    Script.Match n₀.script m (simulate n₀.script.1 n₀.choices c₀ c₁ x y)
      (invoke n₀.script.1 n₀.choices c₀ c₁) :=
  paired (v.maps.prepare v.prepared v.earlier v.high.exactMap x)
    (v.maps.prepare v.prepared v.earlier v.low.exactMap y) _

omit v in
theorem remap_position (z₃ : Shelved e B D P τ₀ ξ γ U₁ j₁ δ₀ Γ U₀)
    (door : V → ℕ) :
    post Γ door = post γ door ∧ inset Γ door B.rank = inset γ door B.rank := by
  have g : Columns.size Γ = Columns.size γ := by
    funext i
    simp only [Columns.size,(z₃.shape i).nodes]
  constructor <;> funext i <;> simp only [post,inset,Columns.start,g]

theorem Registered.top_answers :
    UpperAnswers z₃ (orderTag m κ) π₁ (tones m r) H (post Γ (x₁.door ∘ B.rank))
      (sessionAt n₀ m c₀ c₁ x y) (n₀.grade r p) Δ := by
  apply upper_answers (slots₀:=B.sockets) z₃ v.close.valid v.all
  intro o b j t f d
  change o < κ.1 at b
  change (κ.2.1.2 o).1 = j.val at t
  rw [(remap_position z₃ _).1,← v.maps.files.above b]
  obtain ⟨h,q,w,l,g⟩ := v.toAmend.top b
  refine v.high.ask (v.maps.prepare v.prepared v.earlier v.high.exactMap x)
    v.maps.axis v.all v.active h q ?_ (v.steps.large _ h _ ?_) w ?_ l
  · intro i
    change masks (sheet n₀.raw n₀.raw.plan) _ i.val = true ↔ (orderTag m κ).zone o i
    rw [v.maps.inside.read h (i.isLt.trans_eq v.maps.width),v.maps.top b,
      Pack.Strip.mask,v.maps.upper.flags]
    rfl
  · intro i
    have c : o < x₁.total := by rw [v.maps.files.total];omega
    simp only [logical,rise,v.maps.route,Layout.high,v.maps.files.origin_at c,
      v.maps.files.sizes,decide_eq_true b,ite_true,archiveRow]
    exact d i
  rw [g,t]
  simp [Notice.signAt,tones,Branched.signs,Branched.rowBits]

end NR53.Wedge.Spin.Deferred.Ledger.Masks
