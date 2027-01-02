import NR15.Tier.CqStorm
import NR15.Tier.BwStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}


namespace Express
universe ug
variable {ex : NR15.Exception.Solver.{ug} F} {Q₁ Q₂ : ℕ}

open NR15.Height NR15.Tier.Track NR15.Root.Tidy
variable {ι₀ : ℕ → ℕ}

open NR15.Laurel
variable {χ₁ : Fin n → Bool}

open NR15.Flag.RT
variable {r : Bool} {chk chk₁ : Check F (Fin n)}
  {rel : Fin n → Fin n → Prop} {Δ : Set (Fin n)}



variable {L₁ : ℕ}

variable {ε : ℝ}


local notation "target" => after d T z₀ V₀ W₀ D' p₀ u₁ h₁ a


set_option maxHeartbeats 1600000 in
theorem safe_gate {gate : Set (Fin n) → Prop} (e : Rail.Grant task s d N H R b₁ t₀ T z₀ V₀ W₀ D' p₀ u₁ h₁ a c f root π q₁ Q A₀ O)
    (md : Lobby.Margin c z₀.old (2*T)) (sorted : Canopy.Sorted n z₀.old)
    (active : ∀ i, π i ≠ p i → i ∈ outside c)
    (heard : Arc.Gated z₀.old π J rel Δ gate)
    (down : ∀ L U, L ⊆ U → gate U → gate L)
    (free : ∀ L, gate L → mass (Slice.sort N H b) (rowBits n d) L ≤ N*b ∧ Disjoint L c.hidden)
    (past : ∀ i, π i ≠ p i → due n z₀.old gate i ≤ T)
    (parity : ∀ i, p i % 2 = π i % 2) (bf : 4 ≤ b) :
    Light d N H b c (target) π p ∧ Arc.Aural z₀.old π J rel Δ (target) (chosen (currentPin n (target)) π p) := by
  let τ : Account n := ⟨completed f task,e.base.sleep.stable,p⟩
  obtain ⟨j,Y,v⟩ := e.entered
  have u := received e v (τ:=τ) rfl parity md sorted
  obtain ⟨_,_,w⟩ := u.move.dock
  obtain ⟨r,δ,a₁,a₂⟩ := w.curve
  have h : Fallen n (arrived d z₀ V₀ D' p₀ u₁ h₁ a) T (target) δ :=
    ⟨⟨_,a₁⟩,a₂,u.first.valid,w.typed⟩
  have q (i : Fin n) (a : π i ≠ p i) :=
    illuminate u.origin.chart h w.names w.trees e.ok.tape e.ok.length
      (Glass.closed_labels e.ok.labels (fun _ m => e.base.sleep.same m)
        (fun _ m => e.base.sleep.same_fibre m))
      e.space.pairs e.ok.uniform e.ok.leaves e.base.sleep.stable (active i a) bf
      (by have := e.scale.wide;omega) ((Arc.free free).trans (past i a))
  exact ⟨⟨fun i a => (q i a).1,fun i a => (q i a).2.1,fun i a => (q i a).2.2⟩,
    heard.aural u.origin.chart h w.trees down past⟩

end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil
end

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


open NR53.Phys.Bands
variable {gate : Set (Fin n) → Prop}
variable (day₀ : Day t₀ A' (markedCost w₁ (oldMark p o₀)) dist u₀ D₀ J S log j₀ N H a b₀ M₀
    z V D p₀ c r ρ π τ (rowBits n d) Q A₀ A)
local notation "raise₀" => bumped u₂ o₀ o₁ z.fee
include day₀

set_option maxHeartbeats 3800000 in
theorem restored_gate (ex : NR15.Exception.Solver.{ug} F)
    (cl : Clear c π (rowBits n d) A)
    (aa : ∀ i : Fin n, a₂ i.val = (Recording.label t₀ i).val) (m : Restart.Marks t₀ h₂)
    (bb : Branched.Names (layout t₀) u₂)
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
    Ready ex solver δ₀ n d p N H a b₀ M₀ R t t₁ b₁ k₁ L₁ W u₂ h₂ a₂ o₀ o₁ ∧
    Arrival t₀ A' (markedCost w₁ (oldMark p o₁)) dist u₀ D₀ J S log j₀ N H a b₀ M₀ c r d
      (settle ex solver n d p N H a b₀ M₀ R t₁ b₁ W u₂ h₂ a₂ o₀ o₁) := by
  have m' : Margin c z.old t₁ := by
    intro l α w
    obtain ⟨i,x,d⟩ := md l α w
    exact ⟨i,x,by omega⟩
  have g := grant day₀ cl aa m bb sorted m' count tally sc
  have act := written day₀ bb yes
  have parity := fun i => (cost_step (o₁:=o₁) day₀ bb i).2.2
  obtain ⟨f,g₁⟩ := Express.safe_gate g md sorted (fun i h => (act i h).2) hear down free
    (fun i h => past i (act i h).1 (act i h).2) parity bp
  have c₀ : Tidy.Invoice n z.old (fun i => π i ≠ charged p (raise₀) i) L₁ :=
    Express.active_invoice inv (fun i h => active i (act i h).1 (act i h).2)
  have y := (grids day₀.scan).1
  have fee (i : Fin n) : π i ≤ charged p (raise₀) i ∧ charged p (raise₀) i ≤ π i + 8 :=
    ⟨(cost_step day₀ bb i).1,(cost_step day₀ bb i).2.1⟩
  have hz : 1 ≤ H := by omega
  obtain ⟨s,u⟩ := Express.restore_arc ex g md sorted y f g₁
    c₀ fee parity (inc:=((raise₀).fill p).2.2) (fun _ => rfl)
    (paired (o₁:=o₁) day₀ bb) (quota hz) (quota hz)
    (fun i h => (act i h).1) dk up (by omega) bh iss hs ev dt
  obtain ⟨q,r⟩ := repriced (revised day₀ bb yes observe) cap (steady day₀ bb) u
  exact ⟨⟨day₀.scan.filed,⟨⟨s.1.good,s.1.length,s.1.cost,s.1.rows⟩,s.2⟩,q⟩,r⟩
end NR15.Root.Solo.Relaunch

