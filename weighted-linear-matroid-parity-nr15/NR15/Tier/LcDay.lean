import NR15.Tier.LbDay
import NR15.Split.Gauge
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
  {κ : Replace.Packet F}

open NR15.Root.Solo.Relaunch
open NR15.Flag.Tail
open NR53.Wedge.Spin.Crop
variable {e : Fin n ≃ Fin n} {o₀ o₁ x₀ x₁ : Mem Bool} {J' : Selection p}

open NR53.Phys.Bands
open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable {solver : Sparse.Input F → Sparse.Stage F} {b₁ k₁ mass₀ : ℕ}
  {w₁ : Fin p → ℤ} {u₁ : Cargo.Platform F}

open NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR15.Root.Rank
variable {f₁ : Part F n}

open NR15.Stairs
variable {p₁ : Pitch} {solver₁ : Book.Solver F} {u₃ : ℕ} {f₂ : Part F n}
  {c₀ : Mem ℕ} {j₁ : ℕ} {Δ₁ : Set (Fin n)}

variable {D₁ : I → Act F n} {log₁ : Binder F} {X : Finset (Fin n)}
  {ex : NR15.Exception.Solver.{ug} F}

open NR15.Flag.StaticCost
variable {B₀ : ℕ}

open NR15.Run
open NR15.Flag.StaticCost
variable {T₀ : ℝ}

variable {ns ds ps ms Ns Hs as₀ bs Ms rs levels ks vs js : ι → ℕ}
  {xs : ι → Entry F} {ys : ι → Packing.Choice} {zs : ι → Cargo.Dispatch F}
  {os os₁ xs₁ : ι → Mem Bool} {B₁ : Type} {inp : ι → B₁}

open NR15.Tenure NR15.Capture
variable {deck₀ : Stairs.Deck F} {clocks E₃ : Mem ℕ} {mk₀ : NR15.Chart.Marks F}


variable {root : Fin n → Fin n}
open NR53.Repair.Actual NR53.Repair.Actual.Gauge

def encoded (S : Selection m₀) (x : Mem Bool) : Ordinary.Answer :=
  (x,fun i => decide (∃ j : Fin m₀, j.val = i ∧ j ∈ S))

theorem encode (S : Selection m₀) (w : oldMark p x₁ = J) : Branched.Masks (encoded S x₁) J S := by
  refine ⟨fun i => ?_,fun i => ?_⟩
  · rw [← w]; exact NR15.Marks.mem.symm
  simp only [encoded,decide_eq_true_eq]
  exact ⟨fun ⟨j,v,e⟩ => (Fin.ext v : j = i) ▸ e,fun h => ⟨i,rfl,h⟩⟩

set_option maxHeartbeats 1000000 in
theorem gauge_again
    (d₁ : Docket a₀ c root (localPeer a₀ c) π (signs (rowBits n d)) d x V names flags
      (Spin.physical A) ξ₀ P₀ A₁ B ζ P₁ E q P₂ A₂ C)
    (sp : Space a₀ c) (seen : Observed.Source n d x)
    (ag : Approved (menu a₀ c π (leafPrice n x) (signs (rowBits n d))) root (localPeer a₀ c)
      (leafPrice n x) (signs (rowBits n d)) c.zone)
    (hist : Nested.History (mates a₀) k c ρ π (signs (rowBits n d)) E₀ η δ)
    (old : Saved A' J a₀ (reads A E₀) mk₀)
    (r₀ : Branched.Names a₀ u₂) (mark : oldMark p x₁ = J) :
    Saved A' J a₀ (reads (forestForm C A₂) E₀)
      (NR15.Chart.adjusted p u₂ x₁ (Observed.stack n x).2.1 mk₀) := by
  have quiet := still d₁ sp.pairs
  refine old.shift hist.axes hist.remote ?_ ?_ d₁.changed (legal d₁).unit ?_ ?_ r₀ (encode _ mark)
  · intro i h; funext j
    rw [show _ = _ from (quiet i h j).1]
    simp [axis,Pi.single_apply,Matrix.one_apply,eq_comm]
  · intro i h j hj
    rw [(quiet i h j).2,Matrix.one_apply,ite_eq_right]
    rintro rfl
    exact hj h
  · intro i
    by_cases h : a₀.leg i ∈ c.hidden
    · have e := (d₁.served.shaved.fixed (a₀.leg i) (by rwa [d₁.hidden])).1
      funext j; simp [axisChange,Gauge.byPair,e]
    funext j
    simp [axisChange,Gauge.byPair,localPeer,h]
  intro i
  have out : a₀.unit i ∉ c.zone := by
    rw [sp.cover]
    rintro ⟨j,r⟩
    exact a₀.apart _ _ r
  have e := d₁.mix_outside ag seen out
  funext j
  simp [axisChange,Gauge.byPair,e]

end NR15.Root.Solo.Direct

