import NR15.Tier.DnStorm
import NR15.Tier.DmStorm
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


variable {W₀ : NR53.Forest.Request}

def prepared_job (d N H a b M : ℕ) (v : Pivot.Scroller F)
    (side₀ : NR15.Flag.Macro.Migrate.EntryData F) (W : NR53.Forest.Request) : Branched.Job F :=
  (W,(Rail.desk v.1 (Pivot.view v N H a b M) d v.2.1 v.2.2
    side₀.1 side₀.2.1 side₀.2.2.1).launch)

def train (n d N H a b M R : ℕ) (v : Pivot.Scroller F)
    (side₀ : NR15.Flag.Macro.Migrate.EntryData F) (W : NR53.Forest.Request) (m : ℕ) :=
  Rail.arrival n d H R v.1 (Pivot.view v N H a b M) (full v N H a b M) v.2.1 v.2.2
    side₀.1 side₀.2.1 side₀.2.2.1 W m

def shiftBy (n d p N H a b M R : ℕ) (v : Pivot.Scroller F)
    (side₀ : NR15.Flag.Macro.Migrate.EntryData F) (W : NR53.Forest.Request) (m : ℕ) :=
  let out := train n d N H a b M R (rinse n p side₀.1 v) side₀ W m
  (out.1,rinse n p side₀.1 (rejoin out.2.1 N H a b M))

def Leaves (n d p N H a b M R t : ℕ) (v : Pivot.Scroller F)
    (side₀ : NR15.Flag.Macro.Migrate.EntryData F) (W : NR53.Forest.Request) (m : ℕ) : Prop :=
  let y := rinse n p side₀.1 v
  let out := train n d N H a b M R y side₀ W m
  Rail.Run n d N H R (Rail.finish b t (2*m)) y.1 (Pivot.view y N H a b M)
    (full y N H a b M) y.2.1 y.2.2 side₀.1 side₀.2.1 side₀.2.2.1
    (prepared_job d N H a b M y side₀ W) m ∧ Pivot.Filed out.2.1 N H a b M


theorem run_sheet {Z : Branched.Job F}
    (h : Rail.Run n d N H R l z V U D p₀ u₂ h₂ a₂ Z m) (O : Grid F) :
    Rail.Run n d N H R l (Pivot.wheel z O D p₀).1 V U D p₀ u₂ h₂ a₂ Z m :=
  ⟨⟨h.permit.allowed,h.permit.good,h.permit.width,h.permit.delay,h.permit.cost⟩,h.sized,
    h.positive,h.small,h.cap,h.started⟩

def Presented (A : Mat F m₀ p) (J : Selection p) (L : TreeData)
    (paths : Locations m₀ L.1 (NR53.Forest.count L+1))
    (φ₀ : Fin (NR53.Forest.count L+1) → ℕ)
    (wv : Mem ℤ) (live : Mem Bool)
    (t₀ : Reprice.Task (Ordinary.Name p S₀) n)
    (S : Selection m₀) (key : Branched.Depot F) (m : ℕ) : Prop :=
  ∃ (sub : S ⊆ S₀) (E L' : Type) (_ : Fintype E) (_ : Fintype L')
    (D₁ : Skew.Family F (Fin n) E) (r : Skew.Hubs D₁ L')
    (q : L' → FamilyOut F (Fin n)), Stroke.Briefing A J L paths φ₀ wv live t₀ sub key r q m



theorem switch_job (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) :
    let x := Pivot.wheel z V D p₀
    prepared_job d N H a b₀ M₀ x side₀ (NR53.Forest.request m₀ p wv L live) =
    Rail.job m₀ p wv L live z (Pivot.view x N H a b₀ M₀) d D p₀ side₀.1 side₀.2.1 side₀.2.2.1 := by
  rfl

theorem switch_out (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) (x y : Front.Cabinet F) :
    Rail.out n d H R (Pivot.wheel z V D p₀).1 U D p₀ x y =
      Rail.out n d H R z U D p₀ x y := by
  simp only [Rail.out,Pivot.wheel,
    Rail.revised,Rail.cargo,Shelf.width,Shelf.cut,Shelf.owner,Shelf.board,Shelf.fee,Shelf.old]

theorem switch_desk (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) :
    Rail.desk (Pivot.wheel z V D p₀).1 G d D p₀ u₂ h₂ a₂ =
      Rail.desk z G d D p₀ u₂ h₂ a₂ := by rfl

theorem switch_arrival (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) :
    Rail.arrival n d H R (Pivot.wheel z V D p₀).1 G U D p₀ u₂ h₂ a₂ W₀ m =
      Rail.arrival n d H R z G U D p₀ u₂ h₂ a₂ W₀ m := by
  simp only [Rail.arrival,switch_desk,switch_out]

theorem switch_train (z : Shelf F) (V : Grid F) (D : Postorder.Split.Table)
    (p₀ : Mem ℕ) :
    let x := Pivot.wheel z V D p₀
    train n d N H a b₀ M₀ R x side₀ W₀ m =
      Rail.arrival n d H R z (Pivot.view x N H a b₀ M₀) (full x N H a b₀ M₀)
        D p₀ side₀.1 side₀.2.1 side₀.2.2.1 W₀ m := by
  exact switch_arrival z V D p₀

theorem switch_rinse (n p : ℕ) (u : Addr) (z : Shelf F) (V : Grid F)
    (D : Postorder.Split.Table) (p₀ : Mem ℕ) :
    let keep := sealAt z (Branched.bits (covering n p u))
    rinse n p u (Pivot.wheel z V D p₀) =
      Pivot.wheel (wash z keep) (gone z.width V z.board.2.1 keep) D p₀ := by
  rfl

set_option maxHeartbeats 420000 in
theorem departed
    (f : Cargo.Frame t₀ A' (fun i => wv i.val) (readTree m₀ L) u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ (T₁+4*m) g₀)
    (space : 2*(M₀*M₀) ≤ H)
    (pt : 0 < m) (active : Stroke.sign S live)
    (valid : Feasible A' (fun i => wv i.val) (readTree m₀ L) J₂ S)
    (chart : ForSet m₀ L S paths)
    (lim : paths.Maxima A' (fun i => wv i.val) (readTree m₀ L) J₂ S φ₀)
    (acc : Nested.account (fun i => wv i.val) (readTree m₀ L) J₂ S 0 =
      Nested.account (fun i => wv i.val) (readTree m₀ L) J S (u₀.due D₀))
    (count : g₀.chart.1 ≤ 10*n)
    (tally : Slice.Depth n g₀.chart (Weave.marked N H b₀ (rowBits n d) g₀.chart) t)
    (sc : Rail.Scale n d p N H R b₀ t (2*m))
    (narrow : Rail.Narrow m₀ H L)
    (cap : Capacity n d N H a b₀ M₀ (t+(5*(2*m)+4))) :
    let W := NR53.Forest.request m₀ p wv L live
    let Z := prepared_job d N H a b₀ M₀ (rinse n p side₀.1 g₀.actual) side₀ W
    Leaves n d p N H a b₀ M₀ R t g₀.actual side₀ W m ∧
    Presented A' J₂ L paths φ₀ wv live t₀ S Z.2 m ∧
    Landing t₀ A' (fun i => wv i.val) (readTree m₀ (Stroke.after Z m)) u₀ D₀ J S
      log side₀ j₀ d N H a b₀ M₀ T₁ (4*m) g₀.shape g₀.root g₀.chart (fun _ => False)
        (shiftBy n d p N H a b₀ M₀ R g₀.actual side₀ W m).2 := by
  have day₀ := regular_day f space
  have h := read_day f
  obtain ⟨day₁,cl⟩ := day₀.sealed (coverage day₀.seats h.names)
  have md : Margin g₀.shape g₀.chart (2*m) := by
    intro l α u
    obtain ⟨i,x,w⟩ := f.margin _ _ u
    exact ⟨i,x,by omega⟩
  have g := grant day₁ cl h.initial h.marks h.names f.sorted md count tally sc
  have y := travel day₁ cl pt active valid chart lim acc
  obtain ⟨st,c,y'⟩ := moved_landing (side₀:=side₀) g y day₁.seats day₁.scan.tray.leaves
    day₁.bound day₁.scene f.ready.tray.room f.margin narrow cap
  obtain ⟨j,Y,v⟩ := g.entered
  let keep := sealAt g₀.z (Branched.bits (covering n p side₀.1))
  let V₁ := gone g₀.z.width g₀.grid g₀.z.board.2.1 keep
  have st₁ := run_sheet st V₁
  simp only [Leaves,shiftBy,Cargo.Part.actual,switch_rinse,switch_train,switch_job]
  refine ⟨⟨st₁,c⟩,?_,y'⟩
  exact ⟨_,Tips j,Restart.Main j,inferInstance,inferInstance,_,_,_,g.briefing v y⟩

end NR15.Root.Solo.Relaunch



