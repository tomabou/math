import NR53.LapwingRestoreResult

/-! A single witness carries the recorded changes, restored basis and charged physical board. -/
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
variable {y₁ : Reentry F}
open Phys.Reader Phys.Reader.Collect Phys.Bands.Level Packing Recovery NR53.Wedge.Spin.Deferred.Blocks
variable {x₀ : Cabinet F} {r₁ η c₁ : ℕ} {stack : IndexStack F}
  {addr : Addr} {board₀ : Flip.Board F} {C₁ : Matrix (Fin n) (Fin n) F}
  {D₁ H₁ : ℕ} {s₀ : Fin n → ℤ} {R₁ : Region} {ν : V → R₁.H} {d₀ : V → ℕ}
  {e₁ : Fin y₁.width ↪ Fin n} {X : Upper (Fin y₁.width)}
  {φ₁ : Fin y₁.width → Fin y₁.width} {q₁ : Fin y₁.width → ℤ}
  {σ₁ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y₁.width}
  {P₂ : FamilyOut F (Fin y₁.width)}
  {G₁ : Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
  {C₂ : Form F (Fin y₁.width → F)} {δ : ℝ} {solver : Code F (Blocks.Task F) IDs}
open Circuit Elim
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}
variable {changes : Selection m} {Z₁ : List (Fin y₁.width)} {old bits : Mem Bool}

def Restitution (o : Atlas F V n d m) (K : Mat F d m) (costs : Fin m → ℤ)
    (L : Prices d h) (J₀ : Selection m) (answer : Answer) (y : Reentry F)
    (σ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y.width)
    (solver : Code F (Blocks.Task F) IDs) (d₂ : Desk F) (out : Returned F)
    (e : Fin y.width ↪ Fin n) (D : V → Act F n) (X : Upper (Fin y.width))
    (p₁ q₁ : Fin y.width → ℤ) (t₁ : Fin y.width → Bool)
    (G₁ : Ext F (Fin y.width → F) ≃ₗ[F] Ext F (Fin y.width → F))
    (C₂ : Form F (Fin y.width → F)) : Prop :=
  let p := blend e X o.costs p₁
  let s := blend e X o.base.side (signs t₁)
  let fee := ∑ g, weights o.base D g
  let l := corrected m answer y.addr out.2.1
  let J := chosen m l.1
  ∃ j δ₀ Γ U₀, ∃ sh : Shelved e o.base D o.labels (Branched.ticket o.task) o.costs
      o.shape o.lower j δ₀ Γ U₀,
    let A := (chain sh.base U₀ δ₀ o.order).trans G₁
    ∃ β Z₀ q H, Filled Γ X β univ ∧
      Restored β X.hidden p s q₁ (o.offset D) fee C₂ A Z₀ q H ∧
      (∀ i, i ∈ Z₀ ↔ i ∈ hit solver d₂ (Branched.ticket o.task) e) ∧
      (∀ i : Fin y.width, out.2.1 i.val = true ↔ i ∈ Z₀) ∧
      Flipped out.2.2 e o.base D d₂ o.order Z₀
        (contactForm o.base.sockets o.base o.lower D o.order (Pad e (forestForm C₂ G₁))) H s ∧
      β.Pairs (Restart.eitherWay σ) ∧ β.zone = Restart.realm σ ∧
      (∀ i ∉ Restart.realm σ, q i = twist Z₀ p i) ∧
      Released K costs L J₀ J o.visible l y (renewToll σ J costs)
        (twist Z₀ p) (twist Z₀ s) (Spin.physical H)

end NR53.Wedge.Spin.Deferred.Ledger
