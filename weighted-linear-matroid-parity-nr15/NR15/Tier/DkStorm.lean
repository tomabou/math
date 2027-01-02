import NR15.Tier.DjStorm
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
set_option maxHeartbeats 2400000 in
theorem station_with_clock
    (g : NR15.Flag.Macro.Grant t₀ sub d N H R a b₀ t ℓ mass₀ ν flags z V U D p₀ side₀.1 side₀.2.1 side₀.2.2.1
      c r ρ π τ Q A₀ A)
    (w : Seats t₀ S c (rowBits n d))
    (lg : Weave.Anchored N H a c ρ (rowBits n d))
    (old : u₀.now c ρ π (signs (rowBits n d)) log j₀ D₀)
    (s : Scene A' w₀ dist J ((layout t₀).restrict sub) c ρ π τ (signs (rowBits n d)) Q A₀ A
      (u₀.op D₀) (u₀.charge c π))
    (cap : Accessible n d N H a b₀ M₀ t)
    (md : Margin c z.old T₁) :
    let out := NR15.Flag.Macro.stationary n d N H a flags z V U D p₀ side₀.1 side₀.2.1 side₀.2.2.1
    NR15.Flag.Macro.Static n d N H R a mass₀ (4*(b₀+1)+5+t) ν flags z V D p₀ side₀.1 side₀.2.1 side₀.2.2.1 ∧
    ∃ w' : Cargo.Part F n, w'.actual = out.1 ∧
    Cargo.Frame t₀ A' w₀ dist u₀ D₀ J S log side₀ j₀ d N H a b₀ M₀ T₁ w' ∧
    w'.shape.zone = c.zone ∧ w'.shape.hidden = c.hidden ∧ w'.root = r ∧
    w'.fees = π ∧ topForm w'.edge w'.op = topForm A A₀ ∧ w'.chart.1 ≤ 10*n ∧
    Clocked c w'.shape z.old w'.chart (rowBits n d) (fun _ => False) 0 ∧
    NR15.Flag.Macro.WideDepth n w'.chart N H b₀ d t ∧
    (∀ L₁, Tidy.Invoice n z.old ν L₁ → Tidy.Invoice n w'.chart ν L₁) ∧
    ∀ (rel : Fin n → Fin n → Prop) (Δ : Set (Fin n)) (gate : Set (Fin n) → Prop),
    (∀ L U, L ⊆ U → gate U → gate L) → (∀ L, gate L → Disjoint L c.hidden) →
    Express.Arc.Gated z.old π (topForm A A₀) rel Δ gate →
    Express.Arc.Gated w'.chart π (topForm A A₀) rel Δ gate ∧
    ∀ i, Express.due n w'.chart gate i ≤ Express.due n z.old gate i := by
  obtain ⟨W,j,Y,v⟩ := g.entered
  obtain ⟨cost,ξ₀,P₀,B₀,B,ζ,P₁,E₁,q,P₂,E₂,C,u⟩ := g.station
  let X := Rail.desk z V d D p₀ side₀.1 side₀.2.1 side₀.2.2.1
  let U' := NR15.Flag.Macro.sweep n d N H a flags z U D p₀ X.start
  let W' : Cargo.Part F n := ⟨Rail.next n d z X.start,U',(report n d X.start).2.1,(report n d X.start).2.2,
    ζ,r,completed r t₀,actual n X.start,q,rowBits n d,P₂,E₂,C⟩
  have tr := tray_tilt u.stored (anchor u.docket (labels w g.ok u.identity) lg) u.tally u.count u.runs
    cap.room cap.width cap.rows cap.depth
  have roll := stow_tilt u.ok tr u.grid
  have pay : PayIn c (completed r t₀) π (leafPrice n X.start) := by
    rw [v.leaf]
    exact fun _ _ _ => rfl
  have solo' (i : ↥S) : leafPrice n X.start (((layout t₀).restrict sub).unit i) = -(2*dist.price i.val) := by
    rw [v.leaf]
    have h : ((layout t₀).restrict sub).unit i ∉ c.zone := by
      rw [g.space.cover]
      rintro ⟨j,r⟩
      exact ((layout t₀).restrict sub).apart _ _ r
    have l := s.prices.solo i
    unfold Parent.charge at l
    rwa [blend_ordinary (mt (fun p => c.hidden_subset p) h)] at l
  have cfg := arriveConfig (z:=z) (U:=U') u.docket w g.ok u.identity g.strong g.space old pay s.prices.pair solo' s.real
  have eq : topForm C E₂ = topForm A A₀ := by
    change Spin.physical (forestForm C E₂) = _
    rw [u.docket.changed,u.unit,Repair.transport_one]
  have given₁ : Cargo.Given t₀ side₀ W' :=
    knownChange w g.access u.docket.same cfg.history.space cfg.history.outside
      (fun i e => (outer u.docket i e).2.trans (congrFun v.leaf i))
      s.build.operator s.build.confined cfg.history.build.operator cfg.history.build.confined
      (fun _ _ b => by rw [eq];exact b)
  have r₀ := g.still v
  have charted := v.charted g.bound.toRaw
  have large := g.strong.full g.ok.tape g.ok.length
  have space := spacious g.strong g.ok.leaves
  have pa := partners_local ((layout t₀).restrict sub) c
  have o := g.origin v
  obtain ⟨K,M,g₀,_⟩ := u.docket.transcript
  have ap : Approved (menu ((layout t₀).restrict sub) c π (leafPrice n X.start) (signs (rowBits n d))) (completed r t₀) (localPeer ((layout t₀).restrict sub) c) (leafPrice n X.start) (Front.paint n X.start.1.1) c.zone := by
    rw [r₀.last.paint]
    exact approved pa r₀.last.charges o.labels o.even g.ok.lasting space
  have q₀ := Matching.raw_wide charted (charted_raw g₀ r₀.source r₀.last.levels) large
  have fee : actual n X.start = π := (funext (Matching.wide_still g₀ ap q₀).2).trans v.leaf
  have zero : Prefixes.Pass n 0 X.start X.start := by
    intro i
    exact ⟨0,le_rfl,NR15.Watch.Paths.refl _ _ _,by simp [NR53.Repair.Actual.Middle.Veil.Reserved,NR53.Repair.Actual.Middle.Veil.Reserve]⟩
  have raw := charted_raw g₀ r₀.source r₀.last.levels
  have elapsed : Elapsed c z.old π (rowBits n d) (fun _ => False) 0 X.start :=
    Pinnacle.elapsed zero charted (fun i _ => congrFun v.leaf i)
      raw r₀.last.levels r₀.last.levels
  have post := u.docket.clocked r₀.source elapsed pa pay o.labels o.even g.ok.lasting space
    g.ok.tape.clean.build.separate
  exact ⟨cost,W',rfl,⟨cfg,roll,given₁,rfl,u.sorted,u.docket.margin r₀ charted large v.leaf md⟩,
    u.docket.same,u.docket.hidden,rfl,fee,eq,u.count,post,u.tally,fun _ => g.ticket_after,
    fun _ _ _ down safe z => u.docket.hear r₀ o g.ok.lasting space pa charted large v.leaf
      g.ok.tape g.ok.length g.strong.ripe down safe z⟩
end NR15.Root.Solo.Relaunch

