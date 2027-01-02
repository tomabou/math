import NR15.Tier.KfDay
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

open NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR15.Root.Rank
variable {f₁ : Part F n}


theorem drift (p : Cargo.Flight f f₁ e D p₀) (s : f.shape.Separate) (y : f₁.shape.Separate) :
    Passage N H a e f.shape f.owner f.chart f.bits f₁.shape f₁.owner f₁.chart f₁.bits 0 0 := by
  rw [p.owner,p.tilt]
  exact p.trace.passage N H a f.owner p.shape s y

theorem drift_echo (p : Cargo.Flight f f₁ e D p₀)
    (signal : f.Echo (fun L => Disjoint L f.shape.hidden) Δ) :
    ∃ P, Upper.Kept (Resonant (fun L => Disjoint L f₁.shape.hidden) (e ⁻¹' Δ)
      (orderTag n f₁.chart).Known) true 0 f₁.shape f₁.owner f₁.fees f₁.endFee (signs f₁.bits) P f₁.op := by
  rw [p.owner,p.fee,p.last,p.tilt]
  refine p.trace.resonant p.shape p.tracks signal ?_
  intro L h
  exact Set.disjoint_left.mpr (fun i l w =>
    Set.disjoint_left.mp h (show e.symm i ∈ e ⁻¹' L by simpa) ((hidden_eq p.shape (e.symm i)).mpr
      (by simpa using w)))

def fare (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (δ : ℝ) (n d p N H a b₀ M R b₁ k₁ ℓ mass₀ j₀ : ℕ) [NeZero n]
    (y : Cargo.Dispatch F) (o₀ o₁ : Mem Bool) : Prop :=
  (∀ T : ℝ, Pivot.budget δ N H M ≤ T → NR15.Flag.Macro.Migrate.cost N H ≤ T →
      NR53.Wedge.Spin.Deferred.Ledger.allowance n j₀ ≤ T → Dispatch.Charge y δ T) ∧
  ∃ Δ, ticket ex solver δ n d p N H a b₀ M R b₁ k₁ ℓ mass₀ y.next o₀ o₁ Δ

set_option maxHeartbeats 3000000 in
theorem move (ex : NR15.Exception.Solver.{ug} F)
    (w : Config t₀ A' (markedCost w₁ (oldMark p o₀)) dist u₀ D₀ J S log j₀ f)
    (v : Offer t₀ side N H a b₀ M₀ ℓ f f.grid f.cuts f.index mask (fun i => i ∈ Δ))
    (low : Low N H b₁ f.shape f.chart f.bits 0)
    (sig : f.Echo (fun L => Disjoint L f.shape.hidden) Δ) (yes : Watch t₀ f.shape Δ o₀ o₁)
    (observe : Observe J (oldMark p o₀) (oldMark p o₁))
    (inv : Tidy.Invoice n f.chart (fun i => i ∈ Δ) ℓ)
    (dk : Δ.toFinset.card ≤ k₁)
    (count : lights f.bits = d) (ambient : m₀ ≤ N)
    (lim : Tilt.Limit n N H a b₀ M₀) (space : 2*(M₀*M₀) ≤ H)
    (scale : NR15.Flag.Macro.Scale n d p N H R a b₀ 0)
    (sc : Rail.Scale n d p N H R b₀ 0 0)
    (cap : Capacity n d N H a b₀ M₀ 4)
    (up : b₁+1 < b₀) (bp : 4 ≤ b₁+1) (bh : b₁+1 ≤ H) (ba : a+2 ≤ b₁)
    (fee : (4*a+14)*ℓ ≤ H*mass₀)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n) (dt : 0 < δ₀) :
    let y := dispatchAt n d N H a b₀ M₀ f.actual log m₀ side mask
    let e := ordered n f.lit
    fare ex solver δ₀ n d p N H a b₀ M₀ R (b₁+1) k₁ ℓ mass₀ j₀ y o₀ o₁ ∧
    ∃ (u : Parent F I n k (mates (layout (shift e t₀)))), ∃ (D' : I → Act F n) (z : Part F n),
      Cycle.Bound e u₀ u ∧ u.due D' = u₀.due D₀ ∧ (∀ i, Moved e (D₀ i) (D' i)) ∧
      z.actual = corrected ex solver n d p N H a b₀ M₀ R (b₁+1) y.next o₀ o₁ ∧
      Cargo.Frame (shift e t₀) A' (markedCost w₁ (oldMark p o₁)) dist u D' J S
        y.archive y.next.2 j₀ d N H a b₀ M₀ 0 z ∧
      Passage N H a e f.shape f.owner f.chart f.bits z.shape z.owner z.chart z.bits 0 0 := by
  let e := ordered n f.lit
  have tally : Slice.Depth n f.chart (Weave.marked N H b₀ f.bits f.chart) 0 ∨ H*H ≤ 0 :=
    Or.inl (low.marked v.travel.bound.pos (by omega))
  obtain ⟨u,D',f₁,st,cfg,due,lift,fl,la⟩ := v.depart_move w fee tally scale count ambient
  have pa : Passage N H a e f.shape f.owner f.chart f.bits f₁.shape f₁.owner f₁.chart f₁.bits 0 0 :=
    drift fl v.ok.tape.clean.build.separate la.grant.ok.tape.clean.build.separate
  have lg : Weave.Anchored N H a f₁.shape f₁.owner f₁.bits := by
    intro l α h i p
    obtain ⟨_,_,q,t,r⟩ := pa.site _ _ h
    rw [(r i p).2]
    exact v.travel.leaves q _ (by rw [t] at p;exact p)
  obtain ⟨P,echo⟩ := drift_echo fl sig
  have b : (e ⁻¹' Δ).toFinset.card ≤ k₁ := by
    apply le_trans _ dk
    exact Finset.card_le_card_of_injOn e (by intro i h; exact Set.mem_toFinset.mpr (show i ∈ (e ⁻¹' Δ) from Set.mem_toFinset.mp h)) e.injective.injOn
  obtain ⟨g,z,a₁,r₁,k⟩ := repriced ex cfg la lg lim space sc cap (yes.moved fl.shape)
    observe (pa.low low ba (by simp)) fl.trace.orderly echo (fl.trace.invoice inv) b up bp bh iss hs ev dt
  exact ⟨⟨fun _ => v.charge w fee tally scale count ambient,_,g⟩,u,D',z,st,due,lift,a₁,r₁,pa.trans k⟩

end NR15.Root.Solo.Direct
