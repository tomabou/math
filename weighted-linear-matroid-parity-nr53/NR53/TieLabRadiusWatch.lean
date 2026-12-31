import NR53.TieLabRadiusBound

/-! Bound every tight terminal demand, including after earlier changes in this period. -/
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

open scoped symmDiff
variable {E₀ Vp Z : Selection m} {marks ids : Mem Bool}

set_option maxHeartbeats 2300000 in
theorem Watched.radius [NeZero n]
    (u : Watched o K₀ costs L₀ J₀ book κ₀ l τ₁ c y₀ root board R₁)
    (act : Bound.Live (a₁:=l) τ₁ y₀ c b root board opt rank H N t₀ span tick ρ₀ prior₀
      R₁ g₁ q₁ e₀)
    (info : Bound.Guided (a₁:=l) τ₁ y₀ c root R₁ g₁ q₁ e₀)
    (sv : Stock.Served R₁ y₀ c (Mark.color (layout τ₁) root {i | c.virtual i.val = true}
      (leafPrice n (c.strip y₀))) b (Bottom.names y₀) root (Bottom.refresh (c.strip y₀) board)
      g₁ q₁ d l e₀ opt H N t₀ machine Q₁ v)
    (cover : ∀ i, i ∈ E₀ ∨ i ∈ Vp) (ctl : Controlled K₀ Vp)
    (bound : Fintype.card V₀ ≤ opt.1^8) :
    Radius K₀ costs L₀ J₀ (chosen d l.2)
      (Packing.dispatch (Stock.order (Stock.start c y₀ t₀ d l b.2.2 opt))).1
      (E₀ ∩ o.visible) (opt.1^8) := by
  obtain ⟨e,D,J,C,f,seen,data,ref,legs,path,syn,rates,rep,t,enc⟩ := u.active
  have st := sv.source
  have q := st.image
  have j := sv.multiple
  obtain ⟨parts,z⟩ := q.branches
  obtain ⟨sh,cfg⟩ := act.timed
  obtain ⟨X,P,A₀,h,r⟩ := j.screen z st.display cfg t q.pins q.outside q.still
  have y := Mark.boundary h.lower h.cover cfg q.fixed
    (fun i => (Stock.view_closed t q.fixed i).mpr) (q.large st.display j)
  have cl : ∀ i ∈ Stock.scope R₁ (others R₁ g₁), root i ∈ Stock.scope R₁ (others R₁ g₁) :=
    fun i => (Stock.view_closed t q.fixed i).mp
  have legal : Legal (Stock.axisPrice n y₀) (signs (Stock.columns n y₀)) (matrixForm D₁.form) :=
    fun i => (z.root.priced i).lower
  obtain ⟨Y,Q,A₁,h₁,p⟩ := h.project r y j.odd
  have sums := h.sums y j.odd
  have un := partner_unmixed h.lower (h.cover.trans info.scope) info.named.flags info.named.same
  have tm := act.duration h₁.lower h₁.cover
  have sound := h₁.persistent legs path syn tm rates rep un info.named info.scope cl
    sums.1 sums.2 j.odd D₁.form legal
  have req := st.request
  rw [show e₀ = Restart.Units τ₁ from funext info.units] at req
  exact sound.radius ref z (j.same_parts z p) rfl rfl h₁.direct ((congrArg (fun A => A ∩ o.visible) seen.symm).trans u.visible)
    req u.feasible cover ctl (bound.trans (Nat.le_mul_of_pos_left _ (by decide)))

end NR53.Branched.Rescan.Period
