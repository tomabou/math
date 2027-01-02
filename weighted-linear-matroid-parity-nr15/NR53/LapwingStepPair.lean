import NR53.LapwingModelData
import NR53.LapwingScreenNames

/-! Visible pairs keep their summed prices, and virtual pairs continue to use the prices of their two original legs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
open Spin.Fold Spin.Deferred.Mixed
variable {μ : Fin n → Fin n} {xs ys : List (Slip F (Fin n))} {π' : Fin n → ℤ}
  {κ κ' : Replace.Packet F} {fees : Mem ℤ} {M : Mem (Pile F)}

open Repair Actual.Gauge
variable {R : Reduce.Peel.State F} {mp : Mem (ℕ × F × F)}
open Spin.Deferred.Ledger UpperFile
variable {d h : ℕ} {S₀ : Selection d}
  {τ : Reprice.Task (Ordinary.Name m S₀) n}
  {costs : Fin m → ℤ} {J₀ : Selection m} {L₀ : Prices d h}

open Packing Recovery Phys.Bands.Level Tables
variable {V₀ : Type} [Fintype V₀] [DecidableEq V₀]
  {B₀ : Base V₀ n} {depth : V₀ → ℕ} {H₀ r₀ D₀ : ℕ} {x₀ : Cabinet F}
  {stack : IndexStack F} {R₀ : Region} {ν : V₀ → R₀.H}
  {P₀ : V₀ → Tagged F (Fin n) (Fin m)} {C₀ : Matrix (Fin n) (Fin n) F}
  {τ₀ : Fin n → Fin m → Prop} {s₀ : Fin n → ℤ} {g₀ : V₀}

open Repair.Actual Repair.Actual.Observed Phys.Reader.Collect.Splitter
variable {K₀ : Mat F d m} {b : Addr} {u₀ : Mem ℕ} {shape : Fin n → Spin.Structure (Fin n)}
  {span₀ : Fin n → ℕ} {y₀ : Cabinet F}
open Ordinary Recovery.Extract Substitute.Pool Rack
variable [Fintype U] {D₁ : Family F (Fin n) U} {R₁ : Hubs D₁ G} {T₁ : Set G}
  {δ : ℝ} {p₁ : Recovery.Book.Solver F}
  {H N r t₀ : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₁ : G → Tagged F (Fin n) (Fin (m+n))}
  {board : Tableau F} {l : Answer} {opt : ℕ × ℕ × Bool}
  {g₁ : Fin n → Prop} {q₁ : Fin n → Fin n} {ι : ↥(chosen d l.2) → Fin n}
  {z₀ : Depot F} {τ₁ : Reprice.Task (Ordinary.Name m (chosen d l.2)) n}
open NR53.Interval
variable {k₀ : ℕ} {e₀ : ↥(chosen d l.2) → Fin n} {v : Recovery.Extract.Readout F}
  {task : NR53.Interval.Request F} {machine : Stock.Engine F k₀ δ} {panel : Tableau F}
variable {rank span tick : ℕ} {ρ₀ : Fin n → ℕ} {prior₀ : Cabinet F}
  {ans : Answer} {lab : Mem ℕ}
open NR53.Branched.Rescan.Period.Bound
variable {n₀ κ₀ : ℕ} {book : Ledger.Log F}
    {o : Ledger.Atlas F V₀ n₀ d m}
    {ι₀ : Fin n ↪ Fin n₀} {U₁ : V₀ → Act F n₀}
    {J₁ : Selection m} {Δ : Set (Fin n)} {head : Mem ℕ}
variable {img : Matrix (Fin n) (Fin n) F}

open Restart
variable {U' G' : Type} [Fintype U'] {D' : Family F (Fin n) U'} {R' : Hubs D' G'}
  {pieces' : G' → FamilyOut F (Fin n)} {h' : ℕ} {L' : Prices d h'}

theorem PairedRoots.stable {s₀' : Fin n₀ → ℤ} (u : PairedRoots τ c root)
    (keep : ∀ i ∈ Restart.realm τ, c.virtual i.val ≠ true → root i ≠ i →
      π' (root i) + π' i = π (root i) + π i)
    (k : Fin m) :
    let i := (layout τ).leg (k,false)
    let j := (layout τ).leg (k,true)
    effective ι₀ c.virtual s₀' π' i + effective ι₀ c.virtual s₀' π' j =
      effective ι₀ c.virtual s₀' π i + effective ι₀ c.virtual s₀' π j := by
  intro i j
  have a : i ∈ Restart.realm τ := ⟨(k,false),rfl⟩
  have b : j ∈ Restart.realm τ := ⟨(k,true),rfl⟩
  have y : Recording.label τ i = Recording.label τ j := by
    change Recording.label τ (τ.fst (.inl k)) = Recording.label τ (τ.snd (.inl k))
    simp [Recording.label]
  have z := u.flags i j y
  by_cases l : c.virtual i.val = true
  · simp only [effective,ite_eq_left l,ite_eq_left (z.symm.trans l)]
  have r : c.virtual j.val ≠ true := fun e => l (z.trans e)
  have ne : i ≠ j := τ.diff _
  simp only [effective,ite_eq_right l,ite_eq_right r]
  have q : τ.name (root i) = .inl k := by
    have e := congrArg τ.name (u.ordinary i a l)
    change τ.name (Recording.label τ (root i)) =
        τ.name (Recording.label τ (τ.fst (.inl k))) at e
    simpa [Recording.label] using e
  rcases τ.pairs _ q with t|t
  · have p : root j = i := (u.same i a _ y.symm).trans t
    simpa only [p] using keep j b r (p.trans_ne ne)
  have p : root i = j := t
  simpa only [p,add_comm] using keep i a l (p.trans_ne ne.symm)

end NR53.Branched.Rescan.Period
