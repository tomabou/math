import NR53.WideLabPullSeries
import NR53.WideLabPullRight
import NR53.WideLabHandPaid

/-! The resulting rows evaluate precisely the dual of the entire rollback map. -/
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
open Elim
variable {M₀ : Form F (Fin (span n) → F)} {y₁ y₂ : Fin (span n)}
variable {y₀ : Flank F} {u₀ : Refinement F} {Y₁ : J → Flank F}
  {a₀ : J → Refinement F} {δ : ℝ}
namespace Pull
variable {b₁ : ℕ} {rows : Grid F} {r₁ : Dual F (Fin (span n) → F)}
  {f₁ : Dual F (Fin m → F)} {u₁ : Shift F}
open Replace Replace.Passage
variable {E : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {M₁ : (Fin n → F) →ₗ[F] (Fin n → F)} {u₂ : Factors F}
  {mp : Hand.Mix F} {a₃ : Ids}
open Branched.Rescan.Period.Hidden
variable {W₀ : Fin n → Fin n → F} {R₁ : Reduce.Peel.State F} {η N : ℕ}
  {a₄ : Tables} {board₀ : Flip.Board F} {X₁ : Type} [Fintype X₁]
  {τ₁ : Reprice.Task X₁ n}

def act (d : Desk F) (x : Hand.Print F) (b : ℕ) (g : Grid F) :=
  last x b (before d b g)

theorem act_rep (h : Closing d e B D k σ H) (t : CutList l₀)
    (q : Verified x C root B.side) (z : r ≤ n)
    (b : Anchored B x r D₀ H₀ d₀) (w : Witness B x C root d₀ γ U)
    (a : Original B P τ₀ π₀ γ U) (v : Projection.Inverse x C root r D₀ H₀ W₀)
    (f : Forward n r R₁ W₀) (p : i₁ < b₁) (y : Represents rows i₁ f₁) :
    Represents (act d (Hand.setup (drafted n r R₁ d)) b₁ rows) i₁
      (f₁.comp (rollBack e B.sockets B U D l₀)) := by
  obtain ⟨E,M,μ,Q,pr,g,j₀,p₀,m⟩ := f.basis
  have c := full_action q z b w a t v m
  have u := last_rep pr (h.front t).size (M₁:=M) (fun i => reverse_row j₀ g p₀ i) p
    (before_ok h t y p)
  rw [← c] at u
  exact u

/-! The initial cut and the current desk suffice to identify all the transformed probes. -/
def program (n r : ℕ) (x : Cabinet F) (a : Tables) (d : Desk F) (b : ℕ) (g : Grid F) :=
  act d (Hand.setup (drafted n r (raw n x a) d)) b g

theorem formula [NeZero n] (h : Closing d e B D k σ H) (t : CutList l₀)
    (a : Original B P τ₀ π₀ γ U) (q : Verified x C (Recording.label τ₁) B.side) (z : r ≤ n)
    (b : Anchored B x r D₀ H₀ d₀) (w : Witness B x C (Recording.label τ₁) d₀ γ U)
    (m₁ : Matched x (Recording.label τ₁) B.side)
    (f : Hidden.Ticket n r η N x (tables n r D₀ H₀ x) board₀)
    (p : i₁ < b₁) (y : Represents rows i₁ f₁) :
    Represents (program n r x (tables n r D₀ H₀ x) d b₁ rows) i₁
      (f₁.comp (rollBack e B.sockets B U D l₀)) := by
  obtain ⟨T,v⟩ := Projection.inverse_exists q z D₀ H₀
  exact act_rep h t q z b w a v (Hidden.forward q z f.length b.side m₁ v f.room.setup) p y

end Pull
end Ledger

end NR53.Wedge.Spin.Deferred
