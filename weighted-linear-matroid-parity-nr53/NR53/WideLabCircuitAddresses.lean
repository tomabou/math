import NR53.WideLabCircuitShiftMass

/-! The physical width is tripled once. Only the slots for the chosen cut roots can become active. -/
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

open Branched.Rescan.Period Front Phys Phys.Bands.Level Packing Recovery
open NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Window F} {X₀ : J → Window F}

variable {d : Desk F} {w₀ : J → Desk F}

variable {stack : IndexStack F} {R : Region} {ν : V → R.H} {d₀ : V → ℕ}
  {x : Cabinet F} {C : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {D₀ H₀ : ℕ}

open Circuit
variable {o₁ : Bool} {board : Flip.Board F} {i₁ j₂ : ℕ}

def span (n : ℕ) := n+n+n
def offset (o : Bool) (n : ℕ) := if o then n else n+n
def original (n : ℕ) : Fin n ↪ Fin (span n) :=
  ⟨fun i => ⟨i.val,by unfold span;omega⟩,fun i j h => Fin.ext (congrArg (fun k : Fin (span n) => k.val) h)⟩
def reserve (o : Bool) (n : ℕ) : Fin n ↪ Fin (span n) :=
  ⟨fun i => ⟨offset o n + i.val,by unfold span offset;split <;> omega⟩,
    fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩

theorem disjoint_slots (o : Bool) (i : Fin n) : reserve o n i ∉ Set.range (original n) := by
  rintro ⟨j,h⟩
  have q : j.val = offset o n + i.val := congrArg Fin.val h
  unfold offset at q
  split at q <;> omega

def Base.fresh (B : Base V n) (o : Bool) : V ↪ Fin (span n) :=
  (⟨B.axis,B.injective⟩ : V ↪ Fin n).trans (reserve o n)

def Base.sockets (B : Base V n) : Slots V (original n) :=
  ⟨B.fresh false,B.fresh true,fun g => disjoint_slots false (B.axis g),fun g => disjoint_slots true (B.axis g),
    fun g h q => by
      have m : n+n+(B.axis g).val = n+(B.axis h).val := congrArg Fin.val q
      omega⟩

def seat (B : Base V n) (D : V → Act F n) (o : Bool) (g : V) :=
  if o then pins D g else B.axis g

def position (B : Base V n) (D : V → Act F n) (o : Bool) (g : V) :=
  original n (seat B D o g)

def retire (B : Base V n) (D : V → Act F n) (o : Bool) (i : Fin (span n)) :=
  decide (i ∈ Set.range (position B D o))

def sendTo (B : Base V n) (D : V → Act F n) (o : Bool) (i : Fin (span n)) :=
  if h : i ∈ Set.range (B.fresh o) then position B D o h.choose else i

theorem placed (B : Base V n) (D : V → Act F n) (o : Bool) :
    Circuit.Selection (position B D o) (B.fresh o) (retire B D o) (sendTo B D o) := by
  refine ⟨fun _ => by simp [retire],?_,fun i h => dite_eq_right h⟩
  intro g
  have k : B.fresh o g ∈ Set.range (B.fresh o) := ⟨g,rfl⟩
  rw [sendTo,dite_eq_left k,(B.fresh o).injective k.choose_spec]

end Ledger
end NR53.Wedge.Spin.Deferred
