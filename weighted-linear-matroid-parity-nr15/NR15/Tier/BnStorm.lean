import NR15.Tier.BlStorm
import NR15.Flag.RailArrival
import NR15.Flag.MacroStation
import NR15.Tier.BkStorm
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

set_option maxHeartbeats 1800000 in
theorem moved {J₂ : Selection p} (g : Rail.Grant t₀ sub d N H R b₀ t (2*m) z V U D p₀ u₂ h₂ a₂ c r ρ π τ Q A₀ A)
    (move : Rail.Travel A' J₂ L paths φ₀ wv live t₀ sub m c ρ π τ (signs (rowBits n d)) A₀ A)
    (w : Seats t₀ S c (rowBits n d))
    (lg : Weave.Anchored N H a c ρ (rowBits n d))
    (old : u₀.now c ρ π (signs (rowBits n d)) log j₀ D₀)
    (s : Scene A' (fun i => wv i.val) (readTree m₀ L) J ((layout t₀).restrict sub) c ρ π τ (signs (rowBits n d)) Q A₀ A
      (u₀.op D₀) (u₀.charge c π))
    (narrow : Rail.Narrow m₀ H L)
    (cap : Capacity n d N H a b₀ M₀ (t+(5*(2*m)+4))) :
    let W := NR53.Forest.request m₀ p wv L live
    let Z := Rail.job m₀ p wv L live z V d D p₀ u₂ h₂ a₂
    let out := Rail.arrival n d H R z V U D p₀ u₂ h₂ a₂ W m
    Rail.Run n d N H R (Rail.finish b₀ t (2*m)) z V U D p₀ u₂ h₂ a₂ Z m ∧
    Pivot.Filed out.2.1 N H a b₀ M₀ ∧
    Arrival t₀ A' (fun i => wv i.val) (readTree m₀ (Stroke.after Z m)) u₀ D₀ J S
      log j₀ N H a b₀ M₀ c r d (rejoin out.2.1 N H a b₀ M₀) := by
  have src : Ground t₀ sub A' (fun i => wv i.val) u₀ D₀ J log j₀ N H a z c r ρ π τ d Q A₀ A π :=
    ⟨w,g.ok,g.stored.strong,lg,g.space,old,s.prices.pair,s.real⟩
  obtain ⟨j,Y,v⟩ := g.entered
  have s₀ := g.scale
  have start := g.ride v move s₀.positive
  obtain ⟨_,r₀⟩ := Rail.ends start
  obtain ⟨c₀,pay,solo',ξ₀,P₀,B₀,B,ζ,P₁,E₁,q,P₂,E₂,C,u⟩ := g.walked_rates v move r₀
  exact ⟨⟨c₀,g.sized narrow wv live,s₀.positive,s₀.small,by have := s₀.time;omega,
    ⟨_,_,start⟩⟩,rail src u pay solo' src.real cap⟩

set_option maxHeartbeats 1800000 in
theorem stationed {ℓ mass : ℕ} {ν : Fin n → Prop}
    (g : NR15.Flag.Macro.Grant t₀ sub d N H R a b₀ t ℓ mass ν flags z V U D p₀ u₂ h₂ a₂
      c r ρ π τ Q A₀ A)
    (w : Seats t₀ S c (rowBits n d))
    (lg : Weave.Anchored N H a c ρ (rowBits n d))
    (old : u₀.now c ρ π (signs (rowBits n d)) log j₀ D₀)
    (s : Scene A' w₀ dist J ((layout t₀).restrict sub) c ρ π τ (signs (rowBits n d)) Q A₀ A
      (u₀.op D₀) (u₀.charge c π))
    (cap : Capacity n d N H a b₀ M₀ t) :
    let out := NR15.Flag.Macro.stationary n d N H a flags z V U D p₀ u₂ h₂ a₂
    NR15.Flag.Macro.Static n d N H R a mass (4*(b₀+1)+5+t) ν flags z V D p₀ u₂ h₂ a₂ ∧
    Arrival t₀ A' w₀ dist u₀ D₀ J S log j₀ N H a b₀ M₀ c r d out.1 := by
  have src : Ground t₀ sub A' w₀ u₀ D₀ J log j₀ N H a z c r ρ π τ d Q A₀ A π :=
    ⟨w,g.ok,g.strong,lg,g.space,old,s.prices.pair,s.real⟩
  obtain ⟨W,j,Y,v⟩ := g.entered
  obtain ⟨cost,ξ₀,P₀,B₀,B,ζ,P₁,E₁,q,P₂,E₂,C,u⟩ := g.station
  refine ⟨cost,station src u ?_ ?_ src.real cap⟩
  · rw [v.leaf]
    exact fun _ _ _ => rfl
  intro i
  rw [v.leaf]
  have h : ((layout t₀).restrict sub).unit i ∉ c.zone := by
    rw [g.space.cover]
    rintro ⟨j,r⟩
    exact ((layout t₀).restrict sub).apart _ _ r
  have l := s.prices.solo i
  unfold Parent.charge at l
  rwa [blend_ordinary (mt (fun p => c.hidden_subset p) h)] at l

end NR15.Root.Solo.Relaunch
