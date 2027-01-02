import NR15.Tier.DhStorm
import NR53.FlipLast
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
open NR15.Root.Pivot
open NR15.Root.Mid
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Front (Pile)
open NR53.Wedge Spin Spin.Deferred Spin.Deferred.Nested Wedge.Recover
open NR53.Phys NR53.Phys.Reader.Collect.Balance NR53.Branched.Rescan.Period
open NR15.Flag Finset
open scoped Classical
universe ug
variable {F : Type} [Field F] [DecidableEq F] {ι : Type ug} {δ₀ : ℝ}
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
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ζ ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {f : Fin n → Fin n} {P₀ : FamilyOut F (Fin n)}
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

open Prefixes
variable {J₂ : Selection p}

open NR53.Branched.Rescan.Renew
variable {w₁ : Fin p → ℤ} {o₀ o₁ : Mem Bool}

variable {solver : Sparse.Input F → Sparse.Stage F} {t₁ b₁ L₁ k₁ : ℕ}
  {ν : Fin n → Prop}
open NR15.Flag.StaticCost


open NR15.Root.Cargo

variable {ℓ mass₀ T₁ : ℕ} {side₀ : NR15.Flag.Macro.Migrate.EntryData F}

variable {W' : Pivot.Scroller F} {T₂ T₃ : ℕ} {gate : Set (Fin n) → Prop}
set_option maxHeartbeats 2000000 in
theorem repriced_landing {y₀ : Refit.Return F}
    (src : Ground t₀ sub A' w₀ u₀ D₀ J log j₀ N H a z₀ c r ρ π τ d Q E₀ O book)
    (v : Capacity n d N H a b₀ M₀ t)
    (solo' : ∀ j : ↥S, book (((layout t₀).restrict sub).unit j) = -(2*dist.price j.val))
    (access₀ : Glass.Access c side₀.1 side₀.2.1 side₀.2.2.1 t₀ π τ (rowBits n d) O)
    (lim : Tilt.Limit n N H a b₀ M₀) (parity : ∀ i, book i % 2 = π i % 2)
    (md : Margin c z₀.old (T₁ + 2*t₁))
    (u : Express.TimedReturn t₀ sub d N H b₀ t t₁ b₁ z₀ c r book (topForm O E₀) y₀) :
    Pivot.Filed y₀.1 N H a b₀ M₀ ∧
    Landing t₀ A' w₀ dist u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ T₁ (2*t₁) c r z₀.old
      (Pinnacle.skip N H b₁ (rowBits n d) c) (rinse n p side₀.1 (rejoin y₀.1 N H a b₀ M₀)) := by
  obtain ⟨G,unit,block,x,U,rfl,⟨pay,out⟩,clock,_,_,_,A,_,_,_,_,_,_,_,eq,b⟩ := u
  have h : History (mates ((layout t₀).restrict sub)) (k+1) c ρ book (signs (rowBits n d))
      (u₀.op D₀) (u₀.charge c book) (u₀.due D₀) := Parent.historic src.old
  refine rail_landing src b pay ?_ (real h unit (quiet block) eq src.real) v access₀ lim parity md clock
  intro j
  have k : ((layout t₀).restrict sub).unit j ∉ c.zone := by
    rw [src.space.cover]
    rintro ⟨i,z⟩
    exact ((layout t₀).restrict sub).apart _ _ z
  exact (out _ k).trans (solo' j)


set_option maxHeartbeats 1500000 in
theorem grant_seen
    (day₀ : Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀
      z V D p₀ c r ρ π τ (rowBits n d) Q A₀ A)
    (acc : Glass.Access c u₂ h₂ a₂ t₀ π τ (rowBits n d) A)
    (sorted : NR15.Canopy.Sorted n z.old)
    (md : Margin c z.old t₁) (count : z.old.1 ≤ 10*n)
    (tally : Slice.Depth n z.old (Weave.marked N H b₀ (rowBits n d) z.old) t)
    (sc : Rail.Scale n d p N H R b₀ t t₁) :
    let y := Pivot.wheel z V D p₀
    Rail.Grant t₀ day₀.seats.sub d N H R b₀ t t₁ z (Pivot.view y N H a b₀ M₀)
      (full y N H a b₀ M₀) D p₀ u₂ h₂ a₂ c r ρ π τ Q A₀ A := by
  obtain ⟨_,h,g⟩ := grids day₀.scan
  exact ⟨day₀.scan.ok,g,day₀.scan.tray.toStored,h,acc,day₀.scene.space,
    md,count,by have := day₀.scan.tray.run; omega,tally,under day₀ sorted,sc⟩


open NR53.Phys.Bands
variable (day₀ : Day t₀ A' (markedCost w₁ (oldMark p o₀)) dist u₀ D₀ J S log j₀ N H a b₀ M₀
    z V D p₀ c r ρ π τ (rowBits n d) Q A₀ A)
include day₀

set_option maxHeartbeats 3800000 in
theorem restored_landing (ex : NR15.Exception.Solver.{ug} F)
    (acc : Glass.Access c side₀.1 side₀.2.1 side₀.2.2.1 t₀ π τ (rowBits n d) A)
    (lim : Tilt.Limit n N H a b₀ M₀)
    (remain : Margin c z.old (T₁ + 2*t₁))
    (sorted : NR15.Canopy.Sorted n z.old) (md : Margin c z.old (2*t₁)) (count : z.old.1 ≤ 10*n)
    (tally : Slice.Depth n z.old (Weave.marked N H b₀ (rowBits n d) z.old) t)
    (sc : Rail.Scale n d p N H R b₀ t t₁)
    (cap : Capacity n d N H a b₀ M₀ (t+(5*t₁+4)))
    (yes : Checked t₀ c o₀ o₁ Δ) (observe : Observe J (oldMark p o₀) (oldMark p o₁))
    (down : ∀ L U, L ⊆ U → gate U → gate L)
    (free : ∀ L, gate L → mass (Slice.sort N H b₁) (rowBits n d) L ≤ N*b₁ ∧ Disjoint L c.hidden)
    (past : ∀ i ∈ Δ, i ∈ Pinnacle.outside c →
      Express.due n z.old gate i ≤ t₁)
    (hear : Express.Arc.Gated z.old π (topForm A A₀)
      (Express.neighbours (localPeer ((layout t₀).restrict day₀.seats.sub) c)) Δ gate)
    (inv : Tidy.Invoice n z.old ν L₁) (active : ∀ i ∈ Δ, i ∈ Pinnacle.outside c → ν i)
    (dk : Δ.toFinset.card ≤ k₁) (up : b₁ < b₀) (bp : 4 ≤ b₁) (bh : b₁ ≤ H)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n) (dt : 0 < δ₀) :
    let W := Pivot.wheel z V D p₀
    Ready ex solver δ₀ n d p N H a b₀ M₀ R t t₁ b₁ k₁ L₁ W side₀.1 side₀.2.1 side₀.2.2.1 o₀ o₁ ∧
    Landing t₀ A' (markedCost w₁ (oldMark p o₁)) dist u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ T₁ (2*t₁)
      c r z.old (Pinnacle.skip N H b₁ (rowBits n d) c)
      (rinse n p side₀.1 (settle ex solver n d p N H a b₀ M₀ R t₁ b₁ W side₀.1 side₀.2.1 side₀.2.2.1 o₀ o₁)) := by
  have bb := acc.names
  have m' : Margin c z.old t₁ := by
    intro l α w
    obtain ⟨i,x,d⟩ := md l α w
    exact ⟨i,x,by omega⟩
  have g := grant_seen day₀ acc sorted m' count tally sc
  have act := written day₀ bb yes
  have parity := fun i => (cost_step (o₁:=o₁) day₀ bb i).2.2
  obtain ⟨f,g₁⟩ := Express.safe_gate g md sorted (fun i h => (act i h).2) hear down free
    (fun i h => past i (act i h).1 (act i h).2) parity bp
  have c₀ : Tidy.Invoice n z.old (fun i => π i ≠ charged p (bumped side₀.1 o₀ o₁ z.fee) i) L₁ :=
    Express.active_invoice inv (fun i h => active i (act i h).1 (act i h).2)
  have y := (grids day₀.scan).1
  have fee (i : Fin n) : π i ≤ charged p (bumped side₀.1 o₀ o₁ z.fee) i ∧ charged p (bumped side₀.1 o₀ o₁ z.fee) i ≤ π i + 8 :=
    ⟨(cost_step day₀ bb i).1,(cost_step day₀ bb i).2.1⟩
  have hz : 1 ≤ H := by omega
  obtain ⟨s,u⟩ := Express.timed_restore ex g md sorted y f g₁
    c₀ fee parity (inc:=((bumped side₀.1 o₀ o₁ z.fee).fill p).2.2) (fun _ => rfl)
    (paired (o₁:=o₁) day₀ bb) (quota hz) (quota hz)
    (fun i h => (act i h).1) dk up (by omega) bh iss hs ev dt
  obtain ⟨q,r⟩ := repriced_landing (revised day₀ bb yes observe) cap (steady day₀ bb) acc lim parity remain u
  exact ⟨⟨day₀.scan.filed,⟨⟨s.1.good,s.1.length,s.1.cost,s.1.rows⟩,s.2⟩,q⟩,r⟩
end NR15.Root.Solo.Relaunch


