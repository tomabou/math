import NR53.LapwingModelData
import NR53.LapwingModelPrices

/-! The normalization fixes the hidden part of the current, possibly smaller, ground set. -/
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

theorem Unmixed.quiet (u : Unmixed τ c μ)
    (r : Shorn w c a μ π p s L A C D z R X P A₀)
    (flags : ∀ i, i ∈ X.hidden ↔ c.virtual i.val = true)
    : QuietOn X.hidden (axisChange μ R.2.1) := by
  intro i x j
  have y : c.virtual i.val = true := (flags i).mp x
  have row (k : Fin n) : axisChange μ R.2.1 i k =
      (1 : Matrix (Fin n) (Fin n) F) i k := by
    simp [axisChange,byPair,(r.fixed _ x).1,axis,Pi.single_apply,Matrix.one_apply,eq_comm]
  refine ⟨row _,?_⟩
  by_cases d : j = i
  · subst j
    exact row _
  rw [Matrix.one_apply,ite_eq_right d]
  by_contra k
  have t := axis_support k d
  by_cases b : c.virtual j.val = true
  · exact d ((u.hidden j b).symm.trans t)
  have a : j ∈ Restart.realm τ := by
    by_contra h
    exact d ((u.outer j h).symm.trans t)
  have l := u.mates a b
  rw [t] at l
  exact b ((u.flags _ _ l).symm.trans y)

/-! Rebuild the complete algebraic dictionary from the normalized tape and the actual hidden timers. -/
set_option maxHeartbeats 900000 in
theorem Shorn.persistent
    (v : Shorn w c a μ π p s L A C D z R X P A₀)
    (legs : ∀ i, ι₀ ((layout τ).leg i) = (layout o.task).leg i)
    (path : Lineage o.base U₁)
    (syn : AtClock ι₀ o.base U₁ c.virtual w.root π s (currentLengths n y₀))
    (tm : Durations c y₀ w.root X)
    (rates : Rates (layout τ) J₀ costs L₀ (effective ι₀ c.virtual o.costs π))
    (rep : TableRep o K₀ J₀ τ ι₀ U₁ C)
    (u : Unmixed τ c μ) (ids : PairedRoots τ c w.root)
    (zone : L = Restart.realm τ) (cl : ∀ i ∈ L, w.root i ∈ L)
    (sum : ∀ i j, μ i = j → μ j = i →
      rawFee n R.2.2 i + rawFee n R.2.2 j = π i + π j)
    (unit : ∀ i ∉ L, rawFee n R.2.2 i = π i)
    (odd : ∀ i, s i % 2 = 1) (alt : Alt D) (leg : Legal p s (matrixForm alt)) :
    o.Sound K₀ costs L₀ J₀ τ ι₀ U₁ X (isolate L w.root) w.root
      (rawFee n R.2.2) p s P A₀ (matrixForm alt) := by
  have conf := v.tape.taped.built
  have hid (i) := (tm.hidden i).symm
  have base := syn.synced tm
  have live : Synced ι₀ o.base U₁ X w.root (rawFee n R.2.2) s :=
    base.agree (fun i z => ⟨rfl,(v.fixed i z).2.symm,rfl⟩)
  have now := rep.change base (u.basis v.unit) (u.quiet v hid)
  exact ⟨legs,path,live,ids.named v.cover zone hid,
    isolate_labels v.lower.labels v.cover.subset cl,⟨false,conf⟩,odd,v.lower.uniform,
    leg,fun i e => (v.outside i (by rwa [← v.cover])).symm,
    u.priced (v.cover.trans zone) hid rates sum (fun i h => unit i (by rwa [zone])),
    fun _ t => now.read conf.operator conf.confined.one (v.stored alt) t⟩

end NR53.Branched.Rescan.Period
