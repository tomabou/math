import NR53.LapwingArchiveData
import NR53.WideLabLedgerClosing
import NR53.WideLabBoardRecover
import NR53.WideLabTrialPages
import NR53.InitLabPeriodBroad

/-! The archive at the beginning of a period supplies all original records for a later release. -/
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

structure Backing (o : Atlas F V n d m) (x₀ : Cabinet F) (board₀ : Flip.Board F)
    (addr : Addr) (stack : IndexStack F) (r₁ D₁ H₁ η N : ℕ) : Prop where
  labels : Branched.Names (Branched.layout o.task) addr
  hidden : Hidden.Ticket n r₁ η N x₀ (tables n r₁ D₁ H₁ x₀) board₀
  broad : Bound.Broad n x₀
  colors : o.base.side = tones n r₁
  saved : ∃ (C₁ : Matrix (Fin n) (Fin n) F) (s₀ : Fin n → ℤ) (R₁ : Region)
      (ν : V → R₁.H) (d₀ : V → ℕ),
    Recipe o.base x₀ C₁ (Recording.label o.task) s₀ r₁ m D₁ H₁ stack d₀
      (Branched.ticket o.task) R₁ ν o.labels ∧
    Witness o.base x₀ C₁ (Recording.label o.task) d₀ o.shape o.lower ∧
    TaggedRanges o.base x₀ C₁ (Recording.label o.task) (tables n r₁ D₁ H₁ x₀)
      (Branched.ticket o.task) o.labels o.shape o.lower ∧
    Hidden.Matched x₀ (Recording.label o.task) s₀ ∧
    Flip.Encodes board₀ C₁ (rowBits n r₁)

def atEnd (r₁ m : ℕ) (x₀ : Cabinet F) (stack : IndexStack F) (tbl : Tables)
    (v : Log F) (y₁ : Reentry F) : Desk F :=
  ((v,y₁.source.root,y₁.source.table.1),prior r₁ m x₀ stack tbl)

/-! The current labels route every hidden pin to the saved component without a new search through the input. -/
theorem Backing.closing
    (b₁ : Backing o x₀ board₀ addr stack r₁ D₁ H₁ η N)
    (st : Stored v e₁ o.base D k)
    (snd : o.Sound K costs L J σ₁ e₁ D X φ₁ φ₁ (leafFees y₁.width y₁.source.table)
      q₁ (tones y₁.width y₁.source.rows) P₂ G₁ C₂)
    (loc : InPort y₁.source σ₁ y₁.addr φ₁ y₁.hidden y₁.ranges X)
    (enc : Flip.Encodes y₁.source.table.1 (Spin.physical (forestForm C₂ G₁))
      (rowBits y₁.width y₁.source.rows)) :
    Closing (atEnd r₁ m x₀ stack (tables n r₁ D₁ H₁ x₀) v y₁) e₁ o.base D k
      (rowBits y₁.width y₁.source.rows) (forestForm C₂ G₁) := by
  obtain ⟨C₁,s₀,R₁,ν,d₀,a,_⟩ := b₁.saved
  exact a.closing rfl st snd.synced (fun i _ => loc.current i) enc

end NR53.Wedge.Spin.Deferred.Ledger
