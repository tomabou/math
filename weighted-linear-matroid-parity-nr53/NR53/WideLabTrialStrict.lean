import NR53.WideLabTrialTransport
import NR53.WideLabTrialKeys

/-! A descriptor of an old, strictly lower node in the current coordinates. Its requested grade accounts for the selected axes in that node. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids}
  {Y X : Type} {J : Type*} {T : J → ℝ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)

variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}

open Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε : Fin m ↪ Y₀} {slots : Slots V ε}

variable {ε₀ : Fin n ↪ Y₀} {slots₀ : Slots V ε₀}

variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}

variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

variable {κ₀ : Archive F (Fin n)} {whereAt : ℕ → ℕ} {idx₀ : ℕ}
    {π₃ s₃ : Fin n → ℤ} {C : Matrix (Fin n) (Fin n) F}

structure LowerRequest (e : Fin m ↪ Fin n) (κ₀ : Archive F (Fin n))
    (π₀ s : Fin n → ℤ) (H : Form F (Fin m → F))
    (r₃ : Session F (Fin m)) (r₄ : ℕ → ℤ) (Δ : Set (Fin m))
    (o idx : ℕ) : Prop where
  valid : idx < r₃.arg.1.1
  zone : ∀ i, r₃.group idx i ↔ κ₀.zone o (e i)
  time : r₃.duration idx = (κ₀.flags o).2.2.2.1
  want : ∀ (Z : List (Fin m)), Z.Nodup → Exactly Δ {i | κ₀.zone o (e i)} Z →
    r₃.target idx = (κ₀.flags o).2.2.1 - weight (π₀ ∘ e) Z ∧
    (∀ j, (κ₀.flags o).1 = (κ₀.axes j).val → r₄ idx = s j - weight (s ∘ e) Z) ∧
    ∀ f : Dual F (Fin m → F), (∀ i, κ₀.past o (e i) = f (axis F i)) →
    ∀ y, KernelLine (oddMatrix H Z f) y →
      ∃ z, oddMatrix H Z f *ᵥ z = 0 ∧ z ≠ 0 ∧
        ∀ i, r₃.input idx i = if κ₀.zone o (e i) then raised H Z f z i else 0

theorem LowerRequest.check
    {v : Fin n → F}
    (a : LowerRequest e κ₀ π₀ s₃ H r₃ r₄ Δ o₀ (whereAt o₀))
    (h : Probe κ₀ π₀ s₃ C o₀ L π₃ p s l j v G)
    (eq : physical H = C.submatrix e e)
    (held : j ∈ L) :
    LiftRead e whereAt (LocalRead r₃ r₄ Δ) o₀ L π₃ p s l j v G := by
  intro k u M t c
  subst j
  have same (i) : κ₀.zone o₀ (e i) ↔ i ∈ e ⁻¹' L := h.old.area _
  have use' (Z : List (Fin m)) (n : Z.Nodup) (b : Exactly Δ (e ⁻¹' L) Z) :=
    a.want Z n (fun i => (b i).trans (and_congr_left' (same i).symm))
  have g (i) (q : i ∈ e ⁻¹' L) (j) (b : j ∈ e ⁻¹' L) :
      physical (form M) i j = physical H i j := by
    rw [eq,t.entry]
    exact h.contact _ q _ b
  refine ⟨⟨a.valid,fun i => (a.zone _).trans (same i),a.time.trans h.old.time,?_⟩,?_⟩
  · intro Z n x line
    obtain ⟨w,_,f⟩ := use' Z n x
    have d := local_odd (f:=tipForm M k) g x
    have b : KernelLine (oddMatrix H Z (tipForm M k)) (oddVector (form M) Z (tipForm M k)) := by
      rw [← d]
      exact line
    obtain ⟨z,h₁,h₂,h₃⟩ := f _ (fun i => (h.tip _).trans (t.tip i k).symm) _ b
    refine ⟨?_,z,d.symm ▸ h₁,h₂,fun i => ?_⟩
    · rw [w,h.old.base,Rule.reweight Z (π₃ ∘ e) (π₀ ∘ e)
        (fun i b => (h.same _ ((x i).mp b).1).1)]
      rfl
    rw [h₃,local_lift g x c (show k ∈ e ⁻¹' L from held)]
    simp only [same]
  intro Z n x
  rw [(use' Z n x).2.1 _ h.old.pin,Rule.reweight Z (s ∘ e) (s₃ ∘ e)
    (fun i b => (h.same _ ((x i).mp b).1).2)]
  exact congrArg (· - weight (s₃ ∘ e) Z) (h.same _ held).2.symm

end Ledger
end NR53.Wedge.Spin.Deferred
