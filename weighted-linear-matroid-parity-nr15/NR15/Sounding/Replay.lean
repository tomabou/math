import NR15.Sounding.Witness
import NR15.Sounding.Change
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High.Logbook

open NR53 NR15 Finset
open scoped Classical
open NR53.Front NR53.Phys NR53.Branched NR53.Branched.Refill
open NR53.Repair.Actual NR15.Canopy NR15.Cedar
variable {F : Type} [Field F] [DecidableEq F] {n k l a b t s : ℕ}
  {i j : Fin n} {f g : Replace.Packet F}
  {p q : Pile F} {x y : Cabinet F}
local notation "P" => Old.area n f

open NR53.Phys.Bands
local notation "U" => Prod.fst f

local notation "Q" => Old.area n g
local notation "V" => Prod.fst g
open NR53.Repair.Actual.Middle NR53.Branched.Rescan.Renew NR53.Wedge
variable {d r m : ℕ} {out : Raise.Done F} {labels : Mem ℕ} {v₀ : Grid F}
  {α : Spin.Structure (Fin n)} {π σ χ : Fin n → ℤ} {B : FamilyOut F (Fin n)}
  {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {θ : Bool}

open NR53.Wedge.Spin NR53.Wedge.Spin.Fold
variable {cap : Fin n → ℕ} {f' : Replace.Packet F} {μ : Fin n → Prop} {X Y : Refill.File F}

open NR53.Phys.Reader NR53.Repair.Actual.Forest
variable [NeZero n] {z : Cabinet F} {D : Tableau F} {r₀ p₀ h₀ : ℕ}
  {J : Selection p₀} {S : Selection r₀} {T : Mat F r₀ p₀}
  {τ : Reprice.Task (Ordinary.Name p₀ S) n} {c : Fin p₀ → ℤ}
  {L : Prices r₀ h₀} {l₀ : Ordinary.Answer} {v : Addr}


open NR53.Wedge.Spin.Fold NR53.Branched.Reduce.Peel NR53.Repair
variable {mp : Mem (ℕ × F × F)} {μ₀ : Fin n → Fin n} {xs : List (Slip F (Fin n))}
  {Z : Matrix (Fin n) (Fin n) F}


open NR53.Skew NR53.Phys.Reader.Collect
variable {G E R K : Matrix (Fin n) (Fin n) F}
  {M W : (Fin n → F) →ₗ[F] (Fin n → F)}
  {a₀ : Layout p₀ S n} {X₁ : Reprice.Task (Ordinary.Name p₀ S) n}

open scoped symmDiff
variable {w : Fin p₀ → ℤ} {J₀ : Selection p₀}
  {G₀ : Matrix (Fin n) (Fin n) F} {ρ : Fin n → ℤ}


theorem replay_overlap
    (j : Receipt τ T (markedCost c J) L J l₀ v d k z D)
    (r₀ : Roots (Recording.label τ) (currentPin n z) (shade n z) (evalAt n z.1.1.1.2)
      (piles n z) R M)
    (y₀ : readable n D = Uncut.change R M)
    (h : Bridge.History τ T L c J₀ J σ W K)
    (g : BasisMove (Branched.layout τ) G)
    (y : Pulls E M (Gauge.relabel W G)) (b : Repair.Carries σ (evalAt n z.1.1.1.2) E)
    (e : readable n D = Repair.transport G K)
    (r : Rates (Branched.layout τ) J (markedCost c J₀) L ρ) :
    VerifiedPart n d (pressed n z D).2.1
      (fun i => i ∈ (Branched.layout τ).order (J₀ ∆ J)) (56*(J₀ ∆ J).card+8) := by
  obtain ⟨_,u⟩ := detach (congrArg Prod.fst j.width) j.typed r₀ j.separate j.leaf j.aligned_colors y₀
  obtain ⟨a,⟨_,i⟩,q,_⟩ := Middle.strip u j.holds j.twin
  obtain ⟨_,g₀⟩ := j.archived
  refine rotated g₀ (basis_at i) h (cascade (strip_move u) g)
    (Gauge.retained y _) b ?_ r a ?_
  · exact q.trans ((congrArg (Repair.transport _) e).trans (Repair.transport_comp ..))
  exact congrArg Branched.signs j.tint


end NR15.Root.High.Logbook
