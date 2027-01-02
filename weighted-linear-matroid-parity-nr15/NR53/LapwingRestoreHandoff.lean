import NR53.LapwingRestoreExtract
import NR53.LapwingShelfDelivered

/-! Close the compressed search, including the case without a remaining singleton, and keep the concrete board paid for by this call. -/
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

def Handoff (o : Atlas F V n d m) (K : Mat F d m) (costs : Fin m → ℤ) (L : Prices d h)
    (J₀ : Selection m) (answer : Answer) (y : Reentry F) (v : Log F) (k : ℕ)
    (solver : Code F (Blocks.Task F) IDs) (d₂ : Desk F) (out : Returned F) : Prop :=
  ∃ (σ : Reprice.Task (Ordinary.Name m (chosen d answer.2)) y.width)
      (e : Fin y.width ↪ Fin n) (D : V → Act F n) (c : Upper (Fin y.width)), ∃ φ q P G C,
    Stored v e o.base D k ∧
    o.Sound K costs L (chosen m answer.1) σ e D c φ φ
      (leafFees y.width y.source.table) q (tones y.width y.source.rows) P G C ∧
    InPort y.source σ y.addr φ y.hidden y.ranges c ∧
    SurfaceData σ y.source c q C ∧
    Bound.Face y.source φ c (Spin.physical (forestForm C G)) q P G ∧
    Flip.Encodes y.source.table.1 (Spin.physical (forestForm C G)) (rowBits y.width y.source.rows) ∧
    c.Lasting φ (tones y.width y.source.rows) ∧
    Reduce.Peel.Wide y.width y.source.tape ∧
    (∃ sample, Every (remnant e o.base D o.labels) Set.univ (selectedTags solver d₂ m) sample ∧
      vac ((forestForm C G).C sample) ≠ 0) ∧
    Restitution o K costs L J₀ answer y σ solver d₂ out e D c
      (leafFees y.width y.source.table) q (rowBits y.width y.source.rows) G C

set_option maxHeartbeats 1200000 in
theorem Archived.handoff [NeZero n]
    (a₁ : Archived o K costs L J₀ v k answer y₁ rank maxH N opt)
    (b₁ : Backing o x₀ board₀ addr stack r₁ D₁ H₁ η N)
    (step : k+1 ≤ 64*η^12) (rk : 5*y₁.source.rows ≤ η^12)
    (ps : Fintype.card V ≤ η^8) (u : 0 < δ) (alg : UniformCover δ solver c₁) :
    let a := tables n r₁ D₁ H₁ x₀
    let d₂ := atEnd r₁ m x₀ stack a v y₁
    let out := recoverBoards solver n r₁ x₀ a board₀ d₂ addr
    Authorized n r₁ η N x₀ a board₀ d₂ addr solver c₁ δ ∧
    Handoff o K costs L J₀ answer y₁ v k solver d₂ out := by
  intro a d₂ out
  obtain ⟨σ,e,D,J,c,φ,q,P,G,C,eq,srf,mk,gate,st,ref,snd,loc,lens,face,enc,last,wide,_⟩ :=
    a₁.current.data
  change chosen m answer.1 = J at eq
  subst J
  obtain ⟨paid,del⟩ := b₁.recover st snd loc enc step rk ps u alg
  have ink : o.Lit (chosen m answer.1) (fun i => rowBits y₁.width y₁.source.rows
      ((Branched.layout σ).leg (i,false)) = true) := by
    apply a₁.paint.same
    intro i
    rw [loc.keys.tip]
    simp [rowBits]
  exact ⟨paid,σ,e,D,c,φ,q,P,G,C,st,snd,loc,srf,face,enc,last,wide,
    b₁.sample st snd loc enc step rk ps alg,
    del.restitute snd rfl a₁.visible ink b₁.colors ref a₁.current.feasible loc srf.light mk gate⟩

end NR53.Wedge.Spin.Deferred.Ledger
