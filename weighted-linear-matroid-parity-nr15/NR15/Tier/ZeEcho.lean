import NR15.Tier.ZdEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
open Wedge.Recover Ledger
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {m : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V m} {D : V → Act F m} {θ ρ : (Fin m) → (Fin m)} {π₀ π χ τ π₁ χ₂ p₂ s₂ : (Fin m) → ℤ}
  {l : ℤ} {j₀ i₀ : (Fin m)} {H : Form F ((Fin m) → F)}
  {Γ : V → Upper (Fin m)} {U : V → (Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F))} {P : V → Tagged F (Fin m) (Fin m)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F ((Fin m) → F) ≃ₗ[F] Ext F ((Fin m) → F)}

variable {z : Storage B D θ π₀ Γ U P}

open Replace.Adaptive
open scoped Classical
variable {r₃ : Session F (Fin m)} {r₄ : ℕ → ℤ} {Δ : Set (Fin m)} {idx : ℕ}
variable {κ : Archive F (Fin m)} {top : ℕ → ℕ} {bottom : V → ℕ} {time : V → ℤ}
  {o₀ : ℕ} {v₁ : Fin m → F}
  {w₁ w₂ : ℤ}

local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)

open Crop Circuit
variable {Y₀ : Type} [Fintype Y₀] [DecidableEq Y₀]
  {ε₀ : Fin m ↪ Y₀} {slots₀ : Slots V ε₀}
variable {Λ : Set (Fin m)} {j₃ : Y₀} {K : Form F (Y₀ → F)}
  {g₀ : Fin m → F} {f₀ : Dual F (Y₀ → F)}
  {Z₀ : List (Fin m)} {φ : Fin m → Fin m}
local notation "e₀" => (Function.Embedding.refl (Fin m))


variable {O : V → FamilyOut F (Fin m)} {α : Spin.Structure (Fin m)}
  {a b : Check F (Fin m)} {κ₀ : Archive F (Fin m)}
  {H₀ : Form F (Fin m → F)} {start : V → ℕ}

def LoggedEcho (B : Base V m) (θ : Fin m → Fin m) (π₀ : Fin m → ℤ)
    (Γ : V → Upper (Fin m)) (U : V → Op) (O : V → FamilyOut F (Fin m))
    (κ₀ : Archive F (Fin m)) (start : V → ℕ) (H₀ : Form F (Fin m → F)) (g : V) (Δ : Set (Fin m)) :=
  ∃ (r : Bool) (Q : FamilyOut F (Fin m)) (A₀ : Op) (Z : Form F (Fin m → F)) (v : Fin m → F)
      (h : v (B.axis g) = 1),
    Upper.Taped (NR15.Tier.Track.Echoing Δ (Probe κ₀ π₀ B.side (Spin.physical H₀))) r (start g) (Γ g) θ π₀ (B.price g) B.side Q A₀ ∧
    Legal (B.price g) B.side Z ∧
    Allowed (B.price g) B.side (B.axis g) v ∧
    Confined (liftAt Z (B.axis g) v h) (Γ g).zone ∧
    U g = A₀.trans (liftAt Z (B.axis g) v h) ∧ O g = installed Q (B.price g) Z (B.axis g) v ∧
    Realizes (stretch (B.price g) (B.axis g) 1) B.side (O g) (stars F (B.axis g) (Γ g).zone)

theorem Readdress.echo (e : Readdress a b o₀ idx c.nodes) :
    Readdress (NR15.Tier.Track.Echoing Δ a) (NR15.Tier.Track.Echoing Δ b) o₀ idx c.nodes :=
  fun k h _ _ _ _ _ _ _ _ t co g => ⟨e k h t co g.1,g.2⟩

theorem sinksEcho (z : Saved B θ π₀ Γ U O) (h : Lineage B D)
    (ok : ∀ g, B.legal g (D g)) (t : CutList l₁)
    (a : ∀ g, Tick B D Γ U slots₀ l₁ H r₃ r₄ Δ bottom time g)
    (vacant : ∀ g, ∀ i ∈ (Γ g).zone, ∀ j ∈ (Γ g).zone,
      Spin.physical (form (LinearEquiv.refl _ _)) i j = Spin.physical H i j)
    (entry : ∀ g, LoggedEcho B θ π₀ Γ U O κ₀ start H₀ g Δ)
    (request : ∀ g k, k < (Γ g).nodes →
      LowerRequest e₀ κ₀ π₀ B.side H₀ r₃ r₄ Δ (start g + k) (bottom g + k)) :
    Resonated (z.storage h) bottom time r₃ r₄ Δ := by
  intro g pos
  obtain ⟨r,Q,A₀,Z,v,w,b,leg,c,off,u,y,f⟩ := entry g
  have child := active_move b (Readdress.echo (c:=Γ g) (requests (c:=Γ g) (request g)))
  have tick := (z.storage h).tick z.operator ok t (a g) (vacant g)
  have held := (h g).proper.held
  rw [← z.zone] at held
  rw [y] at f
  rw [u] at tick ⊢
  refine Reserved.cut held z.odd pos child leg c off f ?_ tick (fun u => u g (Set.Subset.refl _))
  intro J x y' m _
  unfold offers at m
  rw [y,u] at m
  exact m

end NR53.Wedge.Spin.Deferred.Nested

namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut

variable {z : Sheet}

variable {a₀ : Raw}

open Agenda Pack

open Replace.Adaptive
variable {s : Script} {x y : Grid F}

variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ₄ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Pack.Strip} {u : Mem ℕ} {δ : ℝ}

variable {Δ : Set (Fin m)} {e : Fin m ↪ Fin n} {idx : Mem ℕ} {κ ω : Replace.Packet F}
  {ξ : Fin m → ℤ} {Z : List (Fin m)} {A : Set (Fin n)} {x₀ : Upper (Fin m)}
  {V : Type} [Fintype V] [DecidableEq V] {j₁ : V → Fin m} {B : Base V m}

variable {κ₁ : Archive F (Fin m)} {κ₀ : Archive F (Fin n)}
  {α : Spin.Structure (Fin m)} {z₂ : ℤ} {ρ : Fin m → Fin m}
  {D : V → Act F m} {π₁ : Fin m → ℤ}
open Columns

variable {M₀ : V → Upper (Fin m)} {base : V → ℕ}
  {x₁ : Agenda.Files} {W : V → ℤ}

variable {g₁ g₂ : V} {h₁ : ℕ}

open NR53.Nested
variable {z₀ : Grid Bool} {h : Mem Bool} {z₁ : Grove}

variable {u₀ u₁ : Assay F} {Λ : Set (Fin m)} {Z₁ : List (Fin n)}
  {A₁ : Form F (Fin n → F)} {f₁ : Module.Dual F (Fin n → F)}

variable {v₀ v₁ : Extension F}

variable {c₀ c₁ : Call F} {ε : Fin m ↪ Fin t}

open Circuit
variable {l₀ l₁ : List V} {Z₀ : List (Fin m)}
  {H H₀ : Form F (Fin m → F)} {G : Form F (Fin (Ledger.span n) → F)}
  {U₁ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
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


open NR53.Wedge.Spin.Deferred.Nested
variable {θ : Fin m → Fin m} {O : V → FamilyOut F (Fin m)}
  {Q : FamilyOut F (Fin m)} {τ : Fin m → ℤ}
local notation "e₀" => (Function.Embedding.refl (Fin m))
variable (v : Detailed n₀ x₁ r p (Function.Embedding.refl _) B B.axis (skeleton M₀) base
    κ ω Δ x₀ D ρ π₁ H k σ ξ U₁ l₁ Z₀ H₀ c₀ c₁ x y)
  (z₃ : Deferred.Nested.Saved B θ ξ M₀ U₁ O) (hist : Lineage B D)
include v

theorem Detailed.lowEcho
    (entry : ∀ g, LoggedEcho B θ ξ M₀ U₁ O (orderTag m ω) base H₀ g Δ)
    (w : Upper.Kept (orderTag m κ).Known true 0 x₀ ρ π₁ τ (palette m r) Q A₀)
    (f : FitsInside x₀.full A₀ (Spin.physical H)) :
    Resonated (z₃.storage hist) (inset (skeleton M₀) (x₁.door ∘ B.rank) B.rank) (restoredTime n₀ B.axis)
      (sessionAt n₀ m c₀ c₁ x y) (agreement n₀ r p) Δ := by
  refine sinksEcho z₃ hist v.close.valid v.all (v.cut_answers z₃) ?_ entry ?_
  · intro h
    obtain ⟨l,a,q,j⟩ := v.maps.sync.hit h
    have z₀ : (M₀ h).zone = a.zone := by
      rw [z₃.zone]
      exact Set.ext j.zone
    rw [z₀]
    exact clear_site w f q
  intro g i h
  have b : base g + i ∈ Agenda.packet (skeleton M₀) base g :=
    mem_packet.mpr ⟨Nat.le_add_right _ _,Nat.add_le_add_left (by simpa [skeleton] using h.le) _⟩
  have z := v.strict (Nat.le_add_right (base g) i) (Nat.add_lt_add_left (by simpa [skeleton] using h) _)
  rw [v.maps.files.below b,port,Nat.add_sub_cancel_left] at z
  exact z

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette

