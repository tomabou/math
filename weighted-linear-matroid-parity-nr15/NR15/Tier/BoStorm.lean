import NR15.Tier.BmStorm
import NR15.Tier.BlStorm
import NR15.Flag.RailArrival
import NR15.Flag.MacroStation
import NR15.Tier.BnStorm
import NR15.Root.MdPeriod
import NR53.LapwingTableChange
import NR53.LapwingSitesCut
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

variable {t₁ : ℕ}
open Prefixes
variable (day₀ : Day t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ z V D p₀ c r ρ π τ
    (rowBits n d) Q A₀ A)
include day₀

theorem unit_fee (j : ↥S) :
    τ (Stroke.unit t₀ day₀.seats.sub j) = -(2*dist.price j.val) := by
  let i := Stroke.unit t₀ day₀.seats.sub j
  have h : i ∉ c.zone := day₀.seats.left _
  have v := day₀.scene.prices.solo j
  change u₀.charge c π i = _ at v
  unfold Parent.charge at v
  rw [blend_ordinary (show i ∉ c.hidden from fun e => h (c.hidden_subset e))] at v
  exact (day₀.scene.outside _ h).trans v

theorem vacant (cl : Clear c π (rowBits n d) A) (i : Fin n)
    (l : i ∉ c.zone) (b : rowBits n d i = false) :
    τ i = 0 ∧ ∀ j, Spin.physical A i j = 0 := by
  have v := cl i (fun w => w.elim l (fun e => by rw [b] at e; contradiction))
  refine ⟨(day₀.scene.outside _ l).trans v.1,fun j => ?_⟩
  change A.val (axis F i) (axis F j) = 0
  rw [v.2]
  rfl

theorem dormant (cl : Clear c π (rowBits n d) A) (i : ↥S₀) (h : i.val ∉ S) :
    τ (Units t₀ i) = 0 ∧ ∀ j, Spin.physical A (Units t₀ i) j = 0 :=
  vacant day₀ cl _ (day₀.seats.left i) (Bool.eq_false_iff.mpr (mt (day₀.seats.color i).mp h))

theorem access (cl : Clear c π (rowBits n d) A)
    (a : ∀ i : Fin n, a₂ i.val = (Recording.label t₀ i).val) (m : Restart.Marks t₀ h₂)
    (b : Branched.Names (layout t₀) u₂) :
    Glass.Access c u₂ h₂ a₂ t₀ π τ (rowBits n d) A := by
  have gates (i : ↥S₀) := vacant day₀ cl _ (day₀.seats.right i) (day₀.seats.blank i)
  refine ⟨⟨day₀.seats.cover,day₀.scene.space.pairs⟩,day₀.scene.outside,?_,?_,?_,
    day₀.seats.blank,a,m,b⟩
  · rintro i ⟨j,rfl⟩;exact (gates j).2
  · rintro i ⟨j,rfl⟩;exact (gates j).1
  intro j
  by_cases l : j.val ∈ S
  · have v : τ (Units t₀ j) = -(2*dist.price j.val) := unit_fee day₀ ⟨_,l⟩
    omega
  rw [(dormant day₀ cl j l).1]
  rfl

theorem under (sorted : NR15.Canopy.Sorted n z.old) :
    EarlierBelow n z.old (fun _ => False) t := by
  have q := Needles.straight day₀.scan.ok.tape day₀.scan.tray.strong.ripe day₀.scan.ok.length
  have v : NR15.Cedar.Marked n z.old z.old.1 :=
    ⟨sorted,fun _ h => ⟨_,q.1.pivot _ h,q.1.addr _ h⟩⟩
  exact fun _ _ _ _ _ _ => (NR15.Pine.fromSorted v).2

set_option maxHeartbeats 1500000 in
theorem grant (cl : Clear c π (rowBits n d) A)
    (aa : ∀ i : Fin n, a₂ i.val = (Recording.label t₀ i).val) (m : Restart.Marks t₀ h₂)
    (bb : Branched.Names (layout t₀) u₂)
    (sorted : NR15.Canopy.Sorted n z.old)
    (md : Margin c z.old t₁) (count : z.old.1 ≤ 10*n)
    (tally : Slice.Depth n z.old (Weave.marked N H b₀ (rowBits n d) z.old) t)
    (sc : Rail.Scale n d p N H R b₀ t t₁) :
    let y := Pivot.wheel z V D p₀
    Rail.Grant t₀ day₀.seats.sub d N H R b₀ t t₁ z (Pivot.view y N H a b₀ M₀)
      (full y N H a b₀ M₀) D p₀ u₂ h₂ a₂ c r ρ π τ Q A₀ A := by
  obtain ⟨_,h,g⟩ := grids day₀.scan
  exact ⟨day₀.scan.ok,g,day₀.scan.tray.toStored,h,access day₀ cl aa m bb,day₀.scene.space,
    md,count,by have := day₀.scan.tray.run; omega,tally,under day₀ sorted,sc⟩

end NR15.Root.Solo.Relaunch
