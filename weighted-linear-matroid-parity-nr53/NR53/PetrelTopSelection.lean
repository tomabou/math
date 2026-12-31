import NR53.RedstartOutput
import NR53.OrielSame
import NR53.OrielPicked
import NR53.InitLabPeriodChoice

/-! The same support that was decoded by the solver produces the nonzero exterior scalar and the selection used by the physical renewal. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period.Stock
open Finset Front Phys Skew Skew.Hubs Wedge
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D r m N t k : ℕ}
  {i j : Fin n}
open Matrix Bands
open scoped Classical
variable {p s : Fin n → ℤ} {L : Set (Fin n)} {γ : Fin n → Bool}
open Phys.Bands.Level
variable {C : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {H : ℕ}
open Wedge.Recover Phys.Reader
variable {B : Plate F n} {P : FamilyOut F (Fin n)}
  {u : Fin n → Pile F} {G U : Type} {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S : Set G} {ρ z₀ : Fin n → F}
variable {π : Fin n → ℤ} {a : Partition n}
  {A : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
variable {t₁ : Palette n m}
open Recovery Recovery.Labels Substitute Substitute.Pool
variable {δ β : ℝ} {p₀ : Recovery.Book.Solver F} {y₀ : Labels.Name (Recovery.Book F)}
  {v₀ : Mem F}
variable {z : WalkData F} {book : Recovery.Book F}
variable {a' : Partition n} {τ : Fin n → Fin n}
variable {c : Stock F} {C₀ : ℕ}
variable {x : Cabinet F} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))} {Ω : Form F (Fin n → F)}

variable {M : ℕ}
open Packing
open Ordinary NR53.Interval
variable {b : Answer} {opt : ℕ × ℕ × Bool} {f : Mem ℕ}
  {g : Fin n → Prop} {u₀ : Fin n → Fin n} {k₀ : ℕ}
  {machine : Recovery.Extract.Machine F k₀ δ}
variable [Fintype U] {e : ↥(chosen r b.2) → Fin n}
open Recovery.Extract
open NR53.Branched.Refill Wedge.Spin
variable {Y : Refill.File F} {o : ℕ} {α : Spin.Structure (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {h₀ : Fin n → Fin n} {B₀ : Fin n → FamilyOut F (Fin n)}
  {z₁ : Extract.Readout F} {task : Request F}
  {atom : Fin (m+n) → Set (Fin n)}

theorem selection
    (u : Residual k₀ task (m+n) r b R S e p s Ω Q₀ t₁.keys.fee z₁)
    (v : Parallel P (Join (fun k => forget (Q₀ k)) S))
    (w : Explains atom L A₀ (Use Q₀ S)) :
    let Δ := chosenAxes atom (chosen (m+n) z₁.1.2.2.2)
    Δ ⊆ L ∧ Picked P p Ω (removed e (chosen r z₁.2.2)) Δ L A₀ := by
  have g := u.2.2.2.2.1
  obtain ⟨_,_,q,_⟩ := g.2
  exact ⟨(w q).1,picked v g fun _ _ _ _ t => w.chose t⟩

end NR53.Branched.Rescan.Period.Stock
