import NR15.Tier.KeDay
import NR15.Tier.HcStorm
import NR15.Flag.MZEcho
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Direct
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {δ₀ : ℝ}
  {n h t m j d d₀ i l k : ℕ} {T : ι → ℝ} {N H a b₀ M₀ Q₀ e₀ : ℕ} [NeZero n]
  {s : Fin n → Bool} {r ρ φ : Fin n → Fin n}
  {c : Upper (Fin n)} {π τ χ : Fin n → ℤ}
  {Q : FamilyOut F (Fin n)} {Δ : Set (Fin n)} {W Z : List (Fin n)}
  {A K : Form F (Fin n → F)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {u y : Ext F (Fin n → F)} {w b : ℤ} {V : Grid F}

open NR15.Tier.Track NR15.Root.Weave NR53.Branched.Restitch
open NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open NR53.Postorder

variable {z : Shelf F} {v ω : Mem Bool}


open NR15.Root.Slice NR15.Root.Mid NR15.Root.Weave NR15.Root.Needles
open NR53.Postorder.Split NR53.Repair.Actual NR53.Wedge.Spin.Deferred.Nested.Cut
variable {D : Postorder.Split.Table} {p₀ : Mem ℕ} {G : Grid F} {Y : List (Fin n)}
  {r₁ : Fin n → Fin n} {Q₁ : FamilyOut F (Fin n)}
  {A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {C B : Form F (Fin n → F)} {q : Fin n → ℤ}

open NR53.Recovery NR53.Recovery.Book.Double NR53.Recovery.Mid.Fir NR53.Recovery.Mid.Fir.Fast
open NR53.Recovery.Mid.Fir.Fast.Segments NR53.Contacts NR53.Phys.Reader.Collect.Balance
open NR53.Postorder.Split.Pages.Compressed
variable {pin : Fin n → Fin n} {R : ℕ} {ξ : Mem ℕ} {live : Mem Bool}

open NR53.Phys.Recording
open scoped symmDiff
variable {p m₀ : ℕ} {S₀ S S' : Selection m₀} {J : Selection p}
  {sub : S ⊆ S₀} {a₀ : Branched.Layout p S n}
  {t₀ : Reprice.Task (Ordinary.Name p S₀) n}
  {dist : Prices m₀ h} {A' : Mat F m₀ p} {w₀ : Fin p → ℤ}
  {δ : ℤ} {η : Fin n → ℤ}
  {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {i₀ : Fin n}

open NR53.Wedge.Spin.Deferred.Ledger Skew
variable {I : Type} [Fintype I] [DecidableEq I] 
  {u₀ : Parent F I n k (mates (layout t₀))} {D₀ : I → Act F n}
  {log : Binder F} {j₀ : ℕ} {keep : Mem Bool} {answer : Packing.Choice}


open NR53.Repair NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle.Veil
open NR53.Repair.Actual.Middle.Veil.Release NR53.Branched.Restart
open NR15.Flag.Lobby Matrix
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {P₀ : FamilyOut F (Fin n)}
  {E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {O : Form F (Fin n → F)} {σ : Fin n → ℤ} {α : Spin.Structure (Fin n)}

open NR53.Branched.Rescan.Period.Bound
variable {book : Fin n → ℤ} {V' : Grid F}

variable {z₀ : Shelf F} {g : Pivot.Scroller F}
open NR53.Repair.Actual.Middle.Veil.Pinnacle

open NR15.Flag.Rail
open NR53.Forest NR53.Branched.Events
open Phase Locations Graph
variable {L : TreeData} {paths : Locations m₀ L.1 (NR53.Forest.count L+1)}
    {φ₀ : Fin (NR53.Forest.count L+1) → ℕ}
    {wv : Mem ℤ} {a₂ : Mem ℕ} {h₂ : Mem F} {u₂ : Addr} {D₂ : Postorder.Split.Table}
    {R₀ : ℕ}

variable {t₁ : ℕ}
open Prefixes

open NR15.Root.Cargo NR15.Flag.Macro.Migrate NR15.Flag
open NR53.Branched.Rescan.Renew
variable {side : EntryData F} {f v₁ : Part F n} {ν : Fin n → Prop}
  {mask : Mem Bool} {ℓ : ℕ} {ζ : Upper (Fin n)}
  {κ η : Replace.Packet F}

open NR15.Root.Solo.Relaunch
open NR15.Flag.Tail
open NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {o₀ o₁ x₀ x₁ : Mem Bool} {J' : Selection p}

open NR53.Phys.Bands
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {solver : Sparse.Input F → Sparse.Stage F} {b₁ k₁ mass₀ : ℕ}
  {w₁ : Fin p → ℤ} {u₁ : Cargo.Platform F}
universe ug


/-- Unpack a dispatched table, reprice all visible flips, and clear the retired rows. -/
def station (n d N H a : ℕ) (u : Cargo.Platform F) :=
  (NR15.Flag.Macro.stationary n d N H a u.marks u.tape.1 u.preview u.tape.1.board.2.2
    u.tape.2.1 u.tape.2.2 u.address u.signs₁ u.labels).1

def corrected (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (n d p N H a b₀ M R b₁ : ℕ) [NeZero n] (u : Cargo.Platform F) (o₀ o₁ : Mem Bool) :=
  rinse n p u.address (Relaunch.settle ex solver n d p N H a b₀ M R 0 b₁
    (station n d N H a u) u.address u.signs₁ u.labels o₀ o₁)

def ticket (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (δ : ℝ) (n d p N H a b₀ M R b₁ k₁ ℓ mass₀ : ℕ) [NeZero n] (u : Cargo.Platform F)
    (o₀ o₁ : Mem Bool) (Δ : Set (Fin n)) :=
  NR15.Flag.Macro.Static n d N H R a mass₀ (4*(b₀+1)+5+0) (fun i => i ∈ Δ)
    u.marks u.tape.1 u.preview u.tape.2.1 u.tape.2.2 u.address u.signs₁ u.labels ∧
  Relaunch.Ready ex solver δ n d p N H a b₀ M R 0 0 b₁ k₁ ℓ (station n d N H a u)
    u.address u.signs₁ u.labels o₀ o₁

set_option maxHeartbeats 3600000 in
theorem repriced (ex : NR15.Exception.Solver.{ug} F)
    (w : Config t₀ A' (markedCost w₁ (oldMark p o₀)) dist u₀ D₀ J S log j₀ f)
    (v : Landed t₀ w.legs.sub d N H R a b₀ 0 ℓ mass₀ (fun i => i ∈ Δ) u₁ f)
    (lg : Weave.Anchored N H a f.shape f.owner f.bits)
    (lim : Tilt.Limit n N H a b₀ M₀)
    (space : 2*(M₀*M₀) ≤ H)
    (sc : Rail.Scale n d p N H R b₀ 0 0)
    (cap : Capacity n d N H a b₀ M₀ 4)
    (yes : Watch t₀ f.shape Δ o₀ o₁) (observe : Observe J (oldMark p o₀) (oldMark p o₁))
    (low : Low N H b₁ f.shape f.chart f.bits 0) (ord : NR15.Reel.Orderly n f.chart)
    (echo : Upper.Kept (Resonant (fun L => Disjoint L f.shape.hidden) Δ (orderTag n f.chart).Known)
      true 0 f.shape f.owner f.fees f.endFee (signs f.bits) Q₁ f.op)
    (inv : Tidy.Invoice n f.chart (fun i => i ∈ Δ) ℓ)
    (dk : Δ.toFinset.card ≤ k₁) (up : b₁+1 < b₀) (bp : 4 ≤ b₁+1) (bh : b₁+1 ≤ H)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n) (dt : 0 < δ₀) :
    ticket ex solver δ₀ n d p N H a b₀ M₀ R (b₁+1) k₁ ℓ mass₀ u₁ o₀ o₁ Δ ∧
    ∃ z : Part F n, z.actual = corrected ex solver n d p N H a b₀ M₀ R (b₁+1) u₁ o₀ o₁ ∧
      Cargo.Frame t₀ A' (markedCost w₁ (oldMark p o₁)) dist u₀ D₀ J S log u₁.side j₀ d N H a b₀ M₀ 0 z ∧
      Passage N H a (Equiv.refl _) f.shape f.owner f.chart f.bits z.shape z.owner z.chart z.bits 0 0 := by
  let gate := Pinnacle.skip N H (b₁+1) (rowBits n d) f.shape
  have g := v.grant
  have a₀ := w.legs
  have b := w.stock
  have c := w.history
  rw [v.check] at a₀ b lg low echo
  rw [congrArg signs v.check] at c
  have cost (i : Fin n) : Express.due n f.chart gate i ≤ 0 :=
    due_from_low ord low (fun _ _ _ p => p)
  have close (L) (u : gate L) (i : Fin n) (m : i ∈ L) (d : i ∈ Δ) :=
    yes.closed g.access.space w.legs.sub i d (Set.disjoint_left.mp u.2 m)
  obtain ⟨m₁,m₂,⟨z,p,r,_,_,_,_,clock⟩,q⟩ :=
    observed_stable (side₀:=u₁.side) (T₁:=0) (t₁:=0) (gate:=gate)
      (gate₁:=fun L => Disjoint L f.shape.hidden) ex g a₀ lg b c lim space g.margin sc cap
      yes.allowed observe (fun _ _ a b => skip_lower a b) (fun _ q => q)
      (fun i _ _ => cost i) echo close (fun _ q _ => q.2)
      inv (fun _ h _ => h) dk up bp bh iss hs ev dt
  refine ⟨?_,z,?_,r,?_⟩
  · unfold ticket station Platform.address Platform.signs₁ Platform.labels
    rw [← v.actual]
    exact ⟨⟨m₁.pos,m₁.scatter,m₁.pre,m₁.post,m₁.good,m₁.width,m₁.delay,m₁.cost⟩,m₂⟩
  · unfold corrected station
    rw [← v.actual]
    exact p
  rw [v.check,r.check]
  rw [← p] at q
  exact Clocked.accrue clock g.ok.tape.clean.build.separate
    (owners b.2.1 r.config.stock.2.1) q

end NR15.Root.Solo.Direct
