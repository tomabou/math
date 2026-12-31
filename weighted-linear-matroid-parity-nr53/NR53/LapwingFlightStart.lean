import NR53.LapwingClockData
import NR53.LapwingCycleGate
import NR53.DunlinWaveOpen
import NR53.InitLabPeriodWindowBounds

/-! One physically issued search together with its algebraic ledger, retained row masks and budget invariants. No top-level optimality or runtime conclusion is a field. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger
open NR53.Branched NR53.Branched.UpperFile NR53.Branched.UpperFile.Wave
open Matrix Finset Skew Wedge Spin Spin.Deferred Front
variable {F : Type} [Field F] [DecidableEq F] {α : Addresses}
variable {x : Wave F}
variable {r : Bool} {root ρ ρ' : Fin x.width → Fin x.width}
  {c : Upper (Fin x.width)} {π p q : Fin x.width → ℤ} {s : Fin x.width → Bool}
  {Δ : Set (Fin x.width)} {Z W : List (Fin x.width)} {w b : ℤ}
  {P₀ P₁ : FamilyOut F (Fin x.width)}
  {A C H : Form F (Fin x.width → F)}
  {A₀ A₁ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
  {t y : Ext F (Fin x.width → F)}

open Crop
variable {V : Type} [Fintype V] {n k : ℕ} {B : Base V n} {D : V → Act F n}
  {v : Log F} {e : Fin x.width ↪ Fin n}
  
open Phys Refill Rescan.Period Recovery.Extract
open scoped Classical symmDiff
variable [DecidableEq V] {m d h : ℕ} {S U : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S) x.width}
  {sub : U ⊆ S} {z : Restart.Labels} {root' : Fin x.width → Fin x.width}
  {M : Mem (Pile F)} {D₀ : ℕ} {len : Mem ℕ}
  {o : Atlas F V n d m} {K : Mat F d m} {costs : Fin m → ℤ} {L : Prices d h}
  {J J₀ : Selection m}
  {g : Fin (z.width x.bitAt) ↪ Fin x.width}
  {τ' : Reprice.Task (Ordinary.Name m U) (z.width x.bitAt)}
  {φ : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {a : Upper (Fin (z.width x.bitAt))} {Q : FamilyOut F (Fin (z.width x.bitAt))}
  {G : Ext F (Fin (z.width x.bitAt) → F) ≃ₗ[F] Ext F (Fin (z.width x.bitAt) → F)}
  {f : Fin (z.width x.bitAt) → Fin (z.width x.bitAt)}
  {T : Fin (z.width x.bitAt) → FamilyOut F (Fin (z.width x.bitAt))}
open NR53.Branched.Rescan.Period.Bound Substitute.Pool Ordinary
variable {answer : Answer} {opt : ℕ × ℕ × Bool} {rank maxH width span tick N : ℕ}
  {head : Mem ℕ} {b₀ : Addr} {lit : Mem Bool}

structure InFlight (o : Atlas F V n d m) (K : Mat F d m)
    (costs : Fin m → ℤ) (L : Prices d h) (J₀ : Selection m)
    (v : Log F) (k : ℕ) (x : Wave F) (S : Selection d)
    (answer : Answer) (b₀ : Addr) (head len : Mem ℕ) (M : Mem (Pile F))
    (D₀ rank maxH width span tick N : ℕ) (opt : ℕ × ℕ × Bool) : Prop where
  subset : chosen d answer.2 ⊆ S
  feas : Feasible K costs L J₀ S
  window : WindowBounds x.width m rank width span tick N opt
  data : ∃ (τ : Reprice.Task (Ordinary.Name m S) x.width) (e : Fin x.width ↪ Fin n)
      (D : V → Act F n) (J : Selection m) (c : Upper (Fin x.width)),
      ∃ root ρ π p s Q G A Δ,
    Branched.Names (Branched.layout τ) b₀ ∧
    (∀ j : ↥S, head (τ.fst (.inr j)).val = (τ.snd (.inr j)).val) ∧
    Stored v e o.base D k ∧ 2 * cost costs J₀ = 2 * cost costs J + o.offset D ∧
    o.Sound K costs L J τ e D c root ρ π p (signs s) Q G A ∧
    Requesting x false c root ρ π p s Q G A Δ
      (removed (Restart.Units τ) (chosen d answer.2)) ∧
    GateFacts τ π p s A ∧ LargeBlocks c root ∧ Lengths c root len ∧ Timed c len ∧
    Wave.Stock x s M D₀ rank N ∧
    5*Fintype.card {i // s i = true} ≤ opt.1^12 ∧
    ∃ lit, Carried lit s maxH span tick len x.job.1 ∧
      ∀ i : Fin x.width, x.cut i.val = true → lit i.val = true

end NR53.Wedge.Spin.Deferred.Ledger
