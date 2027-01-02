import NR15.Tier.LcDay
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

def ChartLanding (t₀ : Reprice.Task (Ordinary.Name p S₀) n)
    (A' : Mat F m₀ p) (w₀ : Fin p → ℤ) (dist : Prices m₀ h)
    (u₀ : Parent F I n k (mates (layout t₀))) (D₀ : I → Act F n)
    (J : Selection p) (S : Selection m₀) (log : Binder F)
    (side₀ : NR15.Flag.Macro.Migrate.EntryData F) (j₀ d N H a b₀ M₀ T₁ T₂ : ℕ)
    (c : Upper (Fin n)) (r : Fin n → Fin n) (κ : Replace.Packet F)
    (skip : Set (Fin n) → Prop) (W : Pivot.Scroller F) (mk : NR15.Chart.Marks F) :=
  ∃ g : Cargo.Part F n, g.actual = W ∧
    Cargo.Frame t₀ A' w₀ dist u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ T₁ g ∧
    g.shape.zone = c.zone ∧ g.shape.hidden = c.hidden ∧ g.root = r ∧ g.chart.1 ≤ 10*n ∧
    Clocked c g.shape κ g.chart (rowBits n d) skip T₂ ∧
    ∀ sub : S ⊆ S₀, NR15.Capture.Saved A' J ((layout t₀).restrict sub) (reads g.medium (u₀.op D₀)) mk

set_option maxHeartbeats 2200000 in
theorem rail_chart
    (src : Ground t₀ sub A' w₀ u₀ D₀ J log j₀ N H a z₀ c r ρ π τ d Q E₀ O book)
    (u : Rail.Recovered t₀ sub d N H b₀ t z c r book A₀ A x U
      ξ₀ P₀ A₁ B ζ P₁ E q P₂ A₂ C)
    (pay : PayIn c (completed r t₀) book (leafPrice n x))
    (solo' : ∀ j : ↥S, leafPrice n x (((layout t₀).restrict sub).unit j) = -(2*dist.price j.val))
    (rep : Branched.Represents A' J S ((layout t₀).restrict sub) (reads (forestForm A A₀) (u₀.op D₀)))
    (v : Capacity n d N H a b₀ M₀ t)
    (access₀ : Glass.Access c side₀.1 side₀.2.1 side₀.2.2.1 t₀ π τ (rowBits n d) O)
    (lim : Tilt.Limit n N H a b₀ M₀) (parity : ∀ i, book i % 2 = π i % 2)
    (md : Margin c z₀.old (T₁ + T₂))
    {marks : NR15.Chart.Marks F} {chosen : Mem Bool}
    (clk : oldMark p chosen = J)
    (saved : NR15.Capture.Saved A' J ((layout t₀).restrict sub)
      (reads (forestForm A A₀) (u₀.op D₀)) marks)
    (clock : Elapsed c z₀.old book (rowBits n d) gate T₂ x) :
    let out := Pivot.wheel (Rail.next n d z x) U (report n d x).2.1 (report n d x).2.2
    Pivot.Filed out N H a b₀ M₀ ∧
    ChartLanding t₀ A' w₀ dist u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ T₁ T₂ c r z₀.old gate
      (rinse n p side₀.1 (rejoin out N H a b₀ M₀))
      (NR15.Chart.adjusted p side₀.1 chosen (Observed.stack n x).2.1 marks) := by
  have lab := labels src.seats src.ok u.identity
  have tr := tray u.stored (anchor u.docket lab src.leaves) u.tally u.count u.runs
    v.room v.width v.rows v.depth
  have g := roll u.ok tr u.grid
  have h := day u.docket src.seats src.ok u.identity src.strong src.space src.old pay
    src.pair solo' rep g
  have q₀ := u.docket.clocked u.source clock (partners_local _ _) pay lab
    (replace_leaves src.ok.leaves parity) src.ok.lasting (spacious src.strong src.ok.leaves)
    src.ok.tape.clean.build.separate
  have ag := approved (partners_local ((layout t₀).restrict sub) c) pay lab (replace_leaves src.ok.leaves parity)
    src.ok.lasting (spacious src.strong src.ok.leaves)
  have sa := Direct.gauge_again u.docket src.space u.source ag (Parent.historic src.old) saved
    (access₀.names.restrict sub) clk
  obtain ⟨a₁,cl⟩ := h.sealed (coverage h.seats access₀.names)
  let z' := Rail.next n d z x
  let w := (Branched.bits (covering n p side₀.1))
  let keep := sealAt z' w
  let rem := remaining ζ (rowBits n d)
  let v : Cargo.Part F n := ⟨wash z' keep,gone z'.width (Road.back z'.width N H a (b₀+1) M₀ z'.old (report n d x).2.1
      (report n d x).2.2 z'.board.2.1 U) z'.board.2.1 keep,
    (report n d x).2.1,(report n d x).2.2,ζ,r,completed r t₀,zeroAt rem (actual n x),zeroAt rem q,
    rowBits n d,P₂,A₂,Nested.shut rem C⟩
  refine ⟨⟨‹NeZero n›,tr.permit⟩,v,rfl,⟨⟨a₁.seats,a₁.bound,a₁.scene⟩,tilt_of a₁.scan lim,
    access a₁ cl access₀.initial access₀.marks access₀.names,rfl,u.sorted,
    q₀.margin (T₁:=T₁) md le_rfl⟩,u.docket.same,u.docket.hidden,rfl,u.count,q₀,fun _ => ?_⟩
  exact sa.trim h.scene.build (Parent.historic h.bound).axes (fun i p => Or.inl p)
    (by
      rintro i (⟨j,rfl⟩|⟨j,rfl⟩)
      · exact Or.inl (h.seats.cover.symm ▸ Set.mem_range_self _)
      exact h.seats.alive j)
end NR15.Root.Solo.Relaunch

