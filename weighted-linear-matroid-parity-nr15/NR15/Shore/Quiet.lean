import NR15.Shore.Packet
import NR15.Tier.XoPairs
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


open NR53.Phys.Reader.Collect NR53.Skew
variable {i₁ : Fin n}

theorem quiet (a : Partners (Gauge.peer τ) xs)
    (c₀ : ∀ z ∈ xs, i ∉ z.domain)
    (g : Good (Gauge.peer τ) (totalMix (Gauge.peer τ) xs) mp) (j : Fin n) :
    Gauge.axesMap τ mp i j = (1 : Matrix (Fin n) (Fin n) F) i j ∧
    Gauge.axesMap τ mp j i = (1 : Matrix (Fin n) (Fin n) F) j i := by
  have b : ∀ z ∈ xs, Gauge.peer τ i ∉ z.domain := by
    intro z m w
    apply c₀ z m
    rw [(a z m).1] at w ⊢
    rcases Set.mem_insert_iff.mp w with h|h
    · exact .inr ((congrArg (Gauge.peer τ) h).symm.trans (Gauge.peer_next τ i)).symm
    have v : Gauge.peer τ i = Gauge.peer τ z.center := h
    exact .inl ((Gauge.peer_next τ i).symm.trans
      ((congrArg (Gauge.peer τ) v).trans (Gauge.peer_next τ z.center)))
  rw [Gauge.read_mix g]
  constructor
  · rw [Gauge.byPair,Matrix.of_apply,Coat.no_mix a c₀]
    simp [axis,Matrix.one_apply,Pi.single_apply,eq_comm]
  by_cases h : j = i
  · subst j
    rw [Gauge.byPair,Matrix.of_apply,Coat.no_mix a c₀]
    simp [axis]
  by_cases u : Gauge.peer τ j = i
  · have k := (congrArg (Gauge.peer τ) u).symm.trans (Gauge.peer_next τ j)
    rw [Gauge.byPair,Matrix.of_apply,← k,Coat.no_mix a b]
    simp [axis,Matrix.one_apply,Pi.single_apply,eq_comm]
  simp [Gauge.byPair,axis,Matrix.one_apply,Pi.single_apply,h,Ne.symm h,Ne.symm u]


end NR15.Root.High.Logbook
