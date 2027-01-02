import NR53.WideLabDischargeDimensions

/-! Fully restore both the upper state and every suspended cut, with bounds for the final deterministic assembler. -/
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
open Circuit Elim NR53.Substitute
variable {d₂ : Desk F} {out : Returned F}
  {t₁ : Fin y₁.width → Bool} {p₁ : Fin y₁.width → ℤ}
variable {changes : Selection m} {Z₁ : List (Fin y₁.width)} {old bits : Mem Bool}
open NR53.Wedge.Spin.Deferred.Ledger.Masks
variable {j₁ : V → Fin y₁.width} {δ₀ : V → Act F y₁.width}
    {Γ : V → Spin.Structure (Fin y₁.width)}
    {U₀ : V → Ext F (Fin y₁.width → F) ≃ₗ[F] Ext F (Fin y₁.width → F)}
    {J₁ : Selection m} {base : V → ℕ} {ξ : Fin n → ℤ}
    {Δ : Set (Fin y₁.width)} {b₁ : Carton F}

variable {M₁ : Form F (Fin y₁.width → F)}
  {Q₀ : Fin y₁.width → ℤ} {χ₁ : Fin n → Bool} {g₁ : V}
open NR53.Wedge.Spin.Deferred.Ledger.Pack

variable {τ₂ : Fin y₁.width → ℤ}
  {M₂ : Form F (Fin y₁.width → F)}
  {β₁ : Spin.Structure (Fin y₁.width)}
  {sample : Ext F (Fin y₁.width → F)}
  {l₂ : Ordinary.Answer}

set_option maxHeartbeats 1150000 in
theorem Archived.restore [NeZero n]
    (a₁ : Archived o K costs L J₀ v k answer y₁ rank maxH N opt)
    (b₀ : Backing o x₀ board₀ addr stack r₁ D₁ H₁ η N)
    (prices : o.costs = leafPrice n x₀)
    (sums : ∀ i : Fin n, Pile.Sums i.val (x₀.2 i.val))
    (lo : 2 ≤ maxH) (hi : maxH ≤ 4*η^4+2)
    (clock : y₁.span ≤ η^2) (limit : y₁.elapsed < y₁.span+2)
    (step : k+1 ≤ 64*η^12) (rk : 5*y₁.source.rows ≤ η^12)
    (ps : Fintype.card V ≤ η^8) (u : 0 < δ) (alg : UniformCover δ solver c₁)
    (scale : opt.1 = η)
    (old : Collect.mass n (Roll.layer (Hidden.keep (tables n r₁ D₁ H₁ x₀) x₀)) ≤ N) :
    let b := dispatchBox n r₁ m D₁ H₁ x₀ board₀ addr stack v y₁ solver
    Ledger.Masks.Size b η N δ ∧ Completed o K costs L b answer η := by
  intro b
  obtain ⟨v,t⟩ := a₁.discharge b₀ prices sums lo hi clock limit step rk ps u alg
  have y : y₁.source.count ≤ 100*N := by
    obtain ⟨σ,e,D,J,c,φ,q,P,G,C,eq,srf,mk,gate,st,ref,snd,loc,lens,face,enc,last,wide,p,_⟩ := a₁.current.data
    exact p
  have s := a₁.filed.slots
  rw [scale] at s
  exact ⟨Receipt.size (b₁:=b) v b₀.hidden old y s step rk ps u,t⟩

end NR53.Wedge.Spin.Deferred.Ledger
