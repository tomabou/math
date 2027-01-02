import NR15.Sounding.Combine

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


theorem strip_move (m : Imported τ α π labels D f M) :
    BasisMove (Branched.layout τ) (changeOf τ D f) := by
  obtain ⟨P₀,A₀,H,c₀,_⟩ := m.saved
  obtain ⟨xs,y,_,r,β,Q₀,t,j,_⟩ := Fold.ByOwner.forest c₀ (Retie.sign_odd _)
  have a₀ : Branched.Aligned (Branched.layout τ) β :=
    ⟨j.zone.trans m.sites.zone,fun zone₀ => j.edge (m.sites.closed zone₀)⟩
  have g := Reduce.stack r (m.size.trans y.symm)
  have h₀ := Reduce.Peel.gather (π:=leafValues n D) g (Layout.peers t a₀) (p₀:=D.2) (fun _ => rfl)
  have a₁ := Gauge.pair_slips t (τ:=τ) (Gauge.lift_respects j.toSimilar m.pairs)
  have h₁ := Reduce.Peel.gather (π:=leafValues n D) g a₁ (p₀:=D.2) (fun _ => rfl)
  apply pairs_only h₁.2.1 h₀.2.1
  obtain ⟨γ,B,E,_,_,e,_⟩ := Fold.ByOwner.strip t (Retie.sign_odd _)
  rw [Gauge.read_mix h₁.2.1]
  exact (Gauge.matrix_ok e a₁).unit

theorem basis_at (m : Imported τ α π labels D f M) :
    Old.basis n f f.1 = M := by
  obtain ⟨_,_,_,k,r,_⟩ := m.saved
  exact (Old.final_basis k.taped m.size).trans r


end NR15.Root.High.Logbook
