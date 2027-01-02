import NR15.Tier.LeDay
import NR15.Tier.DoStorm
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
set_option maxHeartbeats 900000 in
theorem moved_marked {J₂ : Selection p} (g : Rail.Grant t₀ sub d N H R b₀ t (2*m) z V U D p₀ side₀.1 side₀.2.1 side₀.2.2.1 c r ρ π τ Q A₀ A)
    (move : Rail.Travel A' J₂ L paths φ₀ wv live t₀ sub m c ρ π τ (signs (rowBits n d)) A₀ A)
    (w : Seats t₀ S c (rowBits n d))
    (lg : Weave.Anchored N H a c ρ (rowBits n d))
    (old : u₀.now c ρ π (signs (rowBits n d)) log j₀ D₀)
    (s : Scene A' (fun i => wv i.val) (readTree m₀ L) J ((layout t₀).restrict sub) c ρ π τ (signs (rowBits n d)) Q A₀ A
      (u₀.op D₀) (u₀.charge c π))
    (lim : Tilt.Limit n N H a b₀ M₀)
    (md : Margin c z.old (T₁+4*m))
    (narrow : Rail.Narrow m₀ H L)
    {marks : NR15.Chart.Marks F} {chosen : Mem Bool}
    (clk : oldMark p chosen = J)
    (saved : NR15.Capture.Saved A' J ((layout t₀).restrict sub)
      (reads (forestForm A A₀) (u₀.op D₀)) marks)
    (cap : Capacity n d N H a b₀ M₀ (t+(5*(2*m)+4))) :
    let W := NR53.Forest.request m₀ p wv L live
    let Z := Rail.job m₀ p wv L live z V d D p₀ side₀.1 side₀.2.1 side₀.2.2.1
    let out := Rail.arrival n d H R z V U D p₀ side₀.1 side₀.2.1 side₀.2.2.1 W m
    Rail.Run n d N H R (Rail.finish b₀ t (2*m)) z V U D p₀ side₀.1 side₀.2.1 side₀.2.2.1 Z m ∧
    Pivot.Filed out.2.1 N H a b₀ M₀ ∧
    ChartLanding t₀ A' (fun i => wv i.val) (readTree m₀ (Stroke.after Z m)) u₀ D₀ J S
      log side₀ j₀ d N H a b₀ M₀ T₁ (4*m) c r z.old (fun _ => False)
        (rinse n p side₀.1 (rejoin out.2.1 N H a b₀ M₀))
        (NR15.Chart.adjusted p side₀.1 chosen out.2.2 marks) := by
  have src : Ground t₀ sub A' (fun i => wv i.val) u₀ D₀ J log j₀ N H a z c r ρ π τ d Q A₀ A π :=
    ⟨w,g.ok,g.stored.strong,lg,g.space,old,s.prices.pair,s.real⟩
  obtain ⟨j,Y,v⟩ := g.entered
  have s₀ := g.scale
  have start := g.ride v move s₀.positive
  obtain ⟨_,r₀⟩ := Rail.ends start
  obtain ⟨c₀,pay,solo',ξ₀,P₀,B₀,B,ζ,P₁,E₁,q,P₂,E₂,C,u⟩ := g.walked_rates v move r₀
  have fin := rail_chart (side₀:=side₀) src u pay solo' src.real cap g.access lim (fun _ => rfl)
    md clk saved (g.walked_elapsed v move r₀)
  dsimp only [Rail.arrival,Rail.out,Rail.job,Stroke.job] at fin ⊢
  exact ⟨⟨c₀,g.sized narrow wv live,s₀.positive,s₀.small,(Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans s₀.time,
    ⟨_,_,start⟩⟩,fin⟩

end NR15.Root.Solo.Relaunch

