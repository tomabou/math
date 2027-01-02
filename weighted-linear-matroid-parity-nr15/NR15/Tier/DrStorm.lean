import NR15.Tier.DqStorm
import NR15.Tier.DoStorm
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

variable {g₀ : Cargo.Part F n} {κ κ₁ κ₂ : Replace.Packet F}
  {c₀ c₁ c₂ : Upper (Fin n)} {skip₀ : Set (Fin n) → Prop}

variable {ns ds ps Ns Hs as₀ bs Ms Rs ts times levels ks Ls : ι → ℕ}
  {xs : ι → Pivot.Scroller F} {us : ι → Addr} {hs : ι → Mem F} {az : ι → Mem ℕ}
  {os ys : ι → Mem Bool} {sides : ι → NR15.Flag.Macro.Migrate.EntryData F}


abbrev Ticket (F : Type) := Pivot.Card F × ((ℕ × ℕ × ℕ) × ℕ) ×
  NR15.Flag.Macro.Migrate.EntryData F × NR53.Forest.Request × ℕ

def ticket (n d p N H a b M R : ℕ) (v : Pivot.Scroller F)
    (side₀ : NR15.Flag.Macro.Migrate.EntryData F) (W : NR53.Forest.Request) (m : ℕ) : Ticket F :=
  ((v,N,H,a,b,M),((n,d,p),R),side₀,W,m)

abbrev Bus (F : Type) := Pivot.Scroller F × ((ℕ × ℕ × ℕ) × ℕ) ×
  NR15.Flag.Macro.Migrate.EntryData F × ℕ × Grid F × Grid F

theorem fixed_bus : Fixed F (fun x : Bus F =>
    Rail.pack x.2.1.1.1 x.2.1.1.2.1 x.2.2.2.1 x.2.1.2 x.1.1
      x.2.2.2.2.1 x.2.2.2.2.2 x.1.2.1 x.1.2.2 x.2.2.1.1 x.2.2.1.2.1 x.2.2.1.2.2.1) := by
  unfold Rail.pack Glass.ingress
  circuit

def returnTrain {Y Z : Type} (n p N H a b M : ℕ) (u : Addr) (v : Y × Pivot.Scroller F × Z) :=
  (v.1,rinse n p u (rejoin v.2.1 N H a b M))
def trainFile {Y Z : Type} (N H a b M : ℕ) (v : Y × Pivot.Scroller F × Z) : Prop :=
   Pivot.Filed v.2.1 N H a b M
set_option maxHeartbeats 170000 in
omit [NeZero n] in
theorem fileTrain {W : NR53.Forest.Request}
    (h : Leaves n d p N H a b₀ M₀ R t g side₀ W m) :
    trainFile N H a b₀ M₀ (train n d N H a b₀ M₀ R (rinse n p side₀.1 g) side₀ W m) :=
  h.2
set_option maxHeartbeats 170000 in
omit [NeZero n] in
theorem shift_spec (W : NR53.Forest.Request) :
    returnTrain n p N H a b₀ M₀ side₀.1 (train n d N H a b₀ M₀ R (rinse n p side₀.1 g) side₀ W m) =
    shiftBy n d p N H a b₀ M₀ R g side₀ W m := rfl

variable {Ws : ι → NR53.Forest.Request}
    (file : ∀ i, Pivot.Filed (xs i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i))
    (nWide : ∀ i, ns i ≤ Ns i) (pWide : ∀ i, ps i ≤ Ns i)
    (dt : 0 < δ₀)
    (tow : ∀ i, soap (Ns i) (Hs i) ≤ T i)
    (viewCost : ∀ i, Pivot.budget δ₀ (Ns i) (Hs i) (Ms i) ≤ T i)
    (trainCost : ∀ i, Rail.total δ₀ (Ns i) (Hs i) (Rs i) ≤ T i)
    (grant₁ : ∀ i, Leaves (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i)
      (Ms i) (Rs i) (ts i) (xs i) (sides i) (Ws i) (times i))

local notation "unitTrain₀" => fun i => ticket (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i)
      (Ms i) (Rs i) (xs i) (sides i) (Ws i) (times i)
local notation "rinsed₀" => fun i => rinse (ns i) (ps i) (Prod.fst (sides i)) (xs i)
local notation "rTrain₀" => fun i => train (ns i) (ds i) (Ns i) (Hs i) (as₀ i) (bs i)
      (Ms i) (Rs i) ((rinsed₀) i) (sides i) (Ws i) (times i)
local notation "Y₀" => fun i => shiftBy (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i)
      (Ms i) (Rs i) (xs i) (sides i) (Ws i) (times i)

section
include nWide pWide dt tow viewCost

theorem paced_after {Y Z : Type} (responses : ι → Y × Pivot.Scroller F × Z)
    (q : Paced F (unitTrain₀) responses T (fun i => logFactor (Ns i)))
    (f : ∀ i, trainFile (Ns i) (Hs i) (as₀ i) (bs i) (Ms i) (responses i)) :
    Paced F (unitTrain₀) (fun i => returnTrain (ns i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i) (sides i).1 (responses i))
      T (fun i => logFactor (Ns i)) := by
  unfold trainFile at f; unfold returnTrain
  have r := Paced.input (F:=F) (a:=unitTrain₀) (T:=T) (Q:=fun i => logFactor (Ns i))
  have a := r.snd.fst
  have v := r.snd.snd.fst
  have x := (q.snd.fst.pair r.fst.snd).thenPaid (paid_rejoin dt f viewCost)
  have f₁ (i) : Pivot.Filed (rejoin (responses i).2.1 (Ns i) (Hs i) (as₀ i) (bs i) (Ms i))
      (Ns i) (Hs i) (as₀ i) (bs i) (Ms i) := filed_rejoin (f i)
  exact q.fst.pair ((x.pair (a.fst.fst.pair (a.fst.snd.snd.pair v.fst))).thenPaid
    (paid_rinse f₁ nWide pWide tow (fun i => (sides i).1)))
end

include file nWide pWide dt tow viewCost trainCost grant₁

set_option maxHeartbeats 175000 in
theorem paced_train :
    Paced F (unitTrain₀) (rTrain₀) T (fun i => logFactor (Ns i)) := by
  have b : Budget T := fun i => soap_one.trans (tow i)
  have r := Paid.input (F:=F) (a:=unitTrain₀) (T:=T)
  have a := r.snd.fst
  have v := r.snd.snd.fst
  have u := r.snd.snd.snd
  have k := (r.fst.fst.pair (a.fst.fst.pair (a.fst.snd.snd.pair v.fst))).seq
    (paid_rinse file nWide pWide tow (fun i => (sides i).1))
  have p₁ (i) : Pivot.Filed ((rinsed₀) i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i) := file i
  have x := k.pair r.fst.snd
  have g := (x.seq (paid_views dt p₁ viewCost)).snd
  have f := x.seq (paid_full dt p₁ viewCost)
  have d := (k.pair (a.pair (v.pair (r.fst.snd.snd.fst.pair (g.pair f))))).thenFixed fixed_bus b
  have q := Rail.paced_move dt (n₀:=ns) (d₀:=ds) (N₀:=Ns) (H₀:=Hs) (M₀:=Rs)
    (g₁:=fun i => Rail.finish (bs i) (ts i) (2*times i))
    (z₀:=fun i => ((rinsed₀) i).1)
    (V₀:=fun i => Pivot.view ((rinsed₀) i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i))
    (U₀:=fun i => full ((rinsed₀) i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i))
    (D₀:=fun i => ((rinsed₀) i).2.1) (p₁:=fun i => ((rinsed₀) i).2.2)
    (u₀:=fun i => (sides i).1) (h₀:=fun i => (sides i).2.1)
    (a₀:=fun i => (sides i).2.2.1)
    (W₀:=Ws) (m₀:=times) (fun i => (grant₁ i).1)
  exact ((d.pair u).paced (fun i => logFactor (Ns i))).seq (q.mono trainCost)

set_option maxHeartbeats 280000 in
theorem paced_final :
    Paced F (unitTrain₀) (fun i => returnTrain (ns i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i) (sides i).1 ((rTrain₀) i)) T
      (fun i => logFactor (Ns i)) := by
  have q := paced_train file nWide pWide dt tow viewCost trainCost grant₁
  exact paced_after nWide pWide dt tow viewCost (rTrain₀) q (fun i => fileTrain (grant₁ i))

set_option maxHeartbeats 280000 in
theorem paced_shift :
    Paced F (unitTrain₀) (Y₀) T (fun i => logFactor (Ns i)) := by
  have q := paced_final file nWide pWide dt tow viewCost trainCost grant₁
  exact q.congr (fun i => shift_spec (Ws i))

end NR15.Root.Solo.Relaunch
