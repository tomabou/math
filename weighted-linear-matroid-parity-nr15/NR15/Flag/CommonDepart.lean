import NR15.Flag.CommonMoved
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


set_option maxRecDepth 7000
set_option maxHeartbeats 3000000 in
theorem departed_marked
    (f : Cargo.Frame t₀ A' (fun i => wv i.val) (readTree m₀ L) u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ (T₁+4*m) g₀)
    {marks : NR15.Chart.Marks F} {chosen : Mem Bool}
    (clk : oldMark p chosen = J) (tg : NR15.Stairs.Tag t₀ A' J S u₀ D₀ g₀ marks)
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
    ChartLanding t₀ A' (fun i => wv i.val) (readTree m₀ (Stroke.after Z m)) u₀ D₀ J S
      log side₀ j₀ d N H a b₀ M₀ T₁ (4*m) g₀.shape g₀.root g₀.chart (fun _ => False)
        (shiftBy n d p N H a b₀ M₀ R g₀.actual side₀ W m).2
      (NR15.Chart.adjusted p side₀.1 chosen
        (train n d N H a b₀ M₀ R (rinse n p side₀.1 g₀.actual) side₀ W m).2.2 marks) := by
  have day₀ := regular_day f space
  have h := read_day f
  obtain ⟨day₁,cl⟩ := day₀.sealed (coverage day₀.seats h.names)
  have md : Margin g₀.shape g₀.chart (2*m) := by
    intro l α u
    obtain ⟨i,x,w⟩ := f.margin _ _ u
    exact ⟨i,x,by omega⟩
  have g := grant day₁ cl h.initial h.marks h.names f.sorted md count tally sc
  have y := travel day₁ cl pt active valid chart lim acc
  have k := (tg.saved f.config.legs.sub).trim day₀.scene.build (Parent.historic day₀.bound).axes
    (L:=remaining g₀.shape (rowBits n d)) (fun i p => Or.inl p) (by
      rintro i (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact Or.inl (day₀.seats.cover.symm ▸ Set.mem_range_self _)
      exact day₀.seats.alive j)
  obtain ⟨st,c,y'⟩ := moved_marked (side₀:=side₀) g y day₁.seats day₁.scan.tray.leaves
    day₁.bound day₁.scene f.ready.tray.room f.margin narrow clk k cap
  obtain ⟨j,Y,v⟩ := g.entered
  let keep := sealAt g₀.z (Branched.bits (covering n p side₀.1))
  let V₁ := gone g₀.z.width g₀.grid g₀.z.board.2.1 keep
  have st₁ := run_sheet st V₁
  simp only [Leaves,shiftBy,Cargo.Part.actual,switch_rinse,switch_train,switch_job]
  refine ⟨⟨st₁,c⟩,?_,y'⟩
  exact ⟨_,Tips j,Restart.Main j,inferInstance,inferInstance,_,_,_,g.briefing v y⟩

end NR15.Root.Solo.Relaunch




