import NR15.Tier.BoStorm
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
variable (day₀ : Day t₀ A' (fun i => wv i.val) (readTree m₀ L) u₀ D₀ J S log j₀ N H a b₀ M₀
    z V D p₀ c r ρ π τ (rowBits n d) Q A₀ A)
include day₀

set_option maxHeartbeats 1400000 in
theorem travel (cl : Clear c π (rowBits n d) A)
    (pt : 0 < m) (active : Stroke.sign S live)
    (valid : Feasible A' (fun i => wv i.val) (readTree m₀ L) J₂ S)
    (chart : ForSet m₀ L S paths)
    (lim : paths.Maxima A' (fun i => wv i.val) (readTree m₀ L) J₂ S φ₀)
    (acc : Nested.account (fun i => wv i.val) (readTree m₀ L) J₂ S 0 =
      Nested.account (fun i => wv i.val) (readTree m₀ L) J S (u₀.due D₀)) :
    Rail.Travel A' J₂ L paths φ₀ wv live t₀ day₀.seats.sub m c ρ π τ (signs (rowBits n d)) A₀ A := by
  refine ⟨pt,active,valid,chart,lim,unit_fee day₀,
    fun i b => (dormant day₀ cl i b).2,J,u₀.op D₀,u₀.charge c π,k+1,u₀.due D₀,
    ⟨Parent.historic day₀.bound,day₀.scene.prices.pair,day₀.scene.odd,
      forestForm A A₀,rfl,day₀.scene.real⟩,?_⟩
  unfold Nested.account NR53.potential at acc
  unfold Brief.total
  omega

set_option maxHeartbeats 2300000 in
theorem shift (cl : Clear c π (rowBits n d) A)
    (pt : 0 < m) (active : Stroke.sign S live)
    (valid : Feasible A' (fun i => wv i.val) (readTree m₀ L) J₂ S)
    (chart : ForSet m₀ L S paths)
    (lim : paths.Maxima A' (fun i => wv i.val) (readTree m₀ L) J₂ S φ₀)
    (acc : Nested.account (fun i => wv i.val) (readTree m₀ L) J₂ S 0 =
      Nested.account (fun i => wv i.val) (readTree m₀ L) J S (u₀.due D₀))
    (aa : ∀ i : Fin n, a₂ i.val = (Recording.label t₀ i).val)
    (mark : Restart.Marks t₀ h₂) (bb : Branched.Names (layout t₀) u₂)
    (sorted : NR15.Canopy.Sorted n z.old)
    (md : Margin c z.old (2*m)) (count : z.old.1 ≤ 10*n)
    (tally : Slice.Depth n z.old (Weave.marked N H b₀ (rowBits n d) z.old) t)
    (sc : Rail.Scale n d p N H R b₀ t (2*m))
    (narrow : Rail.Narrow m₀ H L)
    (cap : Capacity n d N H a b₀ M₀ (t+(5*(2*m)+4))) :
    let y := Pivot.wheel z V D p₀
    let G := Pivot.view y N H a b₀ M₀
    let W := NR53.Forest.request m₀ p wv L live
    let Z := Rail.job m₀ p wv L live z G d D p₀ u₂ h₂ a₂
    let U := full y N H a b₀ M₀
    let out := Rail.arrival n d H R z G U D p₀ u₂ h₂ a₂ W m
    Rail.Run n d N H R (Rail.finish b₀ t (2*m)) z G U D p₀ u₂ h₂ a₂ Z m ∧
    Pivot.Filed out.2.1 N H a b₀ M₀ ∧
    Arrival t₀ A' (fun i => wv i.val) (readTree m₀ (Stroke.after Z m)) u₀ D₀ J S
      log j₀ N H a b₀ M₀ c r d (rejoin out.2.1 N H a b₀ M₀) := by
  have g := grant day₀ cl aa mark bb sorted md count tally sc
  have y := travel day₀ cl pt active valid chart lim acc
  exact moved g y day₀.seats day₀.scan.tray.leaves day₀.bound day₀.scene narrow cap

end NR15.Root.Solo.Relaunch
