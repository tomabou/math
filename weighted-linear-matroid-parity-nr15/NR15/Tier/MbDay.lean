import NR15.Tier.MaDay
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Restore
open NR15.Root.Solo.Direct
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

open NR15.Stairs
variable {mk₀ : NR15.Chart.Marks F}

open NR15.Tenure NR15.Marks NR15.Flag.Lookahead
variable {deck₀ : Stairs.Deck F} {clocks clocks₁ E₃ : Mem ℕ}
  {ex : NR15.Exception.Solver.{ug} F} {X Y₀ : Selection p} {gate : Set (Fin n) → Prop}
  {p₁ : Pitch} {L₁ L₂ T₁ t₁ B₀ u₃ : ℕ}


set_option maxHeartbeats 3000000 in
theorem landed
    (fr : Cargo.Frame t₀ A' (markedCost w₁ (oldMark p o₀)) dist u₀ D₀ J S log side j₀ d N H a b₀ M₀ 0 f)
    (tg : Tag t₀ A' J S u₀ D₀ f mk₀) (clk : oldMark p x₁ = J)
    (pre : Lookahead.Prior N H b₁ t₁ (layout t₀) f X Y₀ J gate)
    (lim : Tilt.Limit n N H a b₀ M₀) (room : 2*(M₀*M₀) ≤ H)
    (md : Margin f.shape f.chart (2*t₁))
    (tally : Slice.Depth n f.chart (Weave.marked N H b₀ f.bits f.chart) t)
    (sc : Rail.Scale n d p N H R b₀ t t₁)
    (cap : Capacity n d N H a b₀ M₀ (t+(5*t₁+4)))
    (yes : Checked t₀ f.shape o₀ o₁ (axes (layout t₀) X Y₀))
    (observe : Observe J (oldMark p o₀) (oldMark p o₁))
    (inv : Tidy.Invoice n f.chart ν L₁)
    (active : ∀ i ∈ axes (layout t₀) X Y₀, ν i)
    (dk : 2*distance X Y₀ ≤ k₁) (up : b₁ < b₀) (bp : 4 ≤ b₁) (bh : b₁ ≤ H)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (ev : Even n) (dt : 0 < δ₀) :
    let x := liveAt f log side
    let y := repr ex solver n d p N H a b₀ M₀ R t₁ b₁ x o₀ o₁ x₁ mk₀
    certificate ex solver δ₀ n d p N H a b₀ M₀ R t t₁ b₁ k₁ L₁ x o₀ o₁ ∧
    ∃ z : Part F n, y.1 = liveAt z log side ∧
      Cargo.Frame t₀ A' (markedCost w₁ (oldMark p o₁)) dist u₀ D₀ J S log side j₀ d N H a b₀ M₀ 0 z ∧
      Tag t₀ A' J S u₀ D₀ z y.2 ∧
      Passage N H a (Equiv.refl _) f.shape f.owner f.chart f.bits z.shape z.owner z.chart z.bits 0 (2*(2*t₁)) := by
  have w := regular_day fr room
  have free := pre.free
  rw [fr.check] at tally free
  have rem : Margin f.shape f.chart (0+2*t₁) := by rw [Nat.zero_add];exact md
  obtain ⟨cert,⟨z,q,u,_,hh,_,_,clock,sv⟩,stable⟩ :=
    restored_marked (side₀:=side) w ex (read_day fr) lim rem fr.sorted md (Direct.count fr.ready)
      tally sc cap yes observe pre.down free pre.charge (audible fr pre w.seats.sub)
      inv (fun _ h _ => active _ h) (pre.dk.trans dk) up bp bh clk (tg.saved w.seats.sub)
      iss hs ev dt
  refine ⟨cert,z,?_,u,⟨?_,sv⟩,?_⟩
  · exact Prod.ext q.symm rfl
  · intro l h
    rw [hh] at h
    rw [u.check,← fr.check]
    exact tg.face _ h
  rw [fr.check,u.check]
  rw [← q] at stable
  exact Clocked.accrue clock w.scan.ok.tape.clean.build.separate
    (owners fr.config.stock.2.1 u.config.stock.2.1) stable

end NR15.Root.Solo.Restore
