import NR15.Tier.KnDay
import NR15.Flag.RatesTickets
import NR15.Flag.MacroReady
import NR15.Tier.DqStorm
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

open NR15.Stairs
variable {p₁ : Pitch} {solver₁ : Book.Solver F} {u₃ : ℕ} {f₂ : Part F n}
  {c₀ : Mem ℕ} {j₁ : ℕ} {Δ₁ : Set (Fin n)}

variable {D₁ : I → Act F n} {log₁ : Binder F} {X : Finset (Fin n)}
  {ex : NR15.Exception.Solver.{ug} F}

open NR15.Flag.StaticCost
variable {B₀ : ℕ} {x : Entry F}

open NR15.Run
open NR15.Flag.StaticCost
variable {T₀ : ℝ}


structure Bill (δ : ℝ) (n p N H a M b₁ k j m : ℕ) (T : ℝ) : Prop where
  names : p ≤ N
  width : n ≤ N
  clean : soap N H ≤ T
  trial : Pivot.fee δ N H M k ≤ T
  pivot : Pivot.price δ N H a M m (k+2) ≤ T
  migrate : NR15.Flag.Macro.Migrate.cost N H ≤ T
  prior : Ledger.allowance n j ≤ T
  after : Ledger.allowance n (j+1) ≤ T
  station : NR15.Flag.Macro.charge δ N H 1 m ≤ T
  final : Relaunch.bill δ N H M 1 b₁ k (24*k+8) ≤ T

theorem Bill.pay (v : Bill δ₀ n p N H a M₀ b₁ k₁ j₀ mass₀ T₀) :
    Pivot.budget δ₀ N H M₀ ≤ T₀ := (le_max_left ..).trans v.trial

def regular (δ : ℝ) (N H M B k : ℕ) :=
  envelope δ N H (M+1) B (32*(k+1))

theorem bill
    (dt : 0 < δ₀) (shape : Shape N H M₀)
    (c : 4*a+14 ≤ B₀) (m : H ≤ B₀*M₀) (v : H ≤ B₀*B₀) (b : b₁ ≤ B₀)
    (w : n ≤ N) (u : p ≤ N) (l : j₀+1 ≤ 10*(H*H)) (h : k₁ ≤ 36*(H*H)) :
    Bill δ₀ n p N H a M₀ b₁ k₁ j₀ (StaticCost.quot H B₀ (24*k₁+8)) (regular δ₀ N H M₀ B₀ k₁) := by
  have r : Shape N H (M₀+1) := ⟨shape.large,shape.room,by omega⟩
  have s : Shape N H 1 := ⟨shape.large,shape.room,le_rfl⟩
  refine ⟨u,w,soap_bound r dt,(shape.envelope_trial dt v h).trans ?_,
    (shape.envelope_pivot (k:=k₁+2) (K:=24*k₁+8) dt c m le_rfl).trans ?_,
    r.envelope_migrate dt,r.envelope_ledger dt w (by omega),r.envelope_ledger dt w l,
    (s.envelope_macro (K:=24*k₁+8) (B:=B₀) dt le_rfl).trans ?_,
    (shape.envelope_restore (R:=1) (K:=24*k₁+8) (k:=k₁) dt b).trans ?_⟩
  all_goals exact envelope_mono dt (by omega) le_rfl (by omega)

theorem package_cost
    (sz : Size p₁ n p m₀)
    (dt : 0 < δ₀) (c : 4*p₁.a+14 ≤ B₀) (m : p₁.H ≤ B₀*p₁.width 0)
    (v : p₁.H ≤ B₀*B₀) (b : p₁.far 0+2 ≤ B₀)
    (l : j₀+1 ≤ 10*(p₁.H*p₁.H)) (h : k₁ ≤ 2*p₁.rows) :
    Bill δ₀ n p p₁.N p₁.H p₁.a (p₁.width 0) (p₁.far 0+2) k₁ j₀
      (StaticCost.quot p₁.H B₀ (24*k₁+8)) (regular δ₀ p₁.N p₁.H (p₁.width 0) B₀ k₁) := by
  have w := sz.lim.room
  have small : n ≤ p₁.N := by omega
  have height := sz.cap.rows
  exact bill dt ⟨sz.lim.active.trans_le sz.lim.small,by omega,sz.lim.active⟩
    c m v b small (sz.sc.names.trans small) l (by omega)

end NR15.Root.Solo.Direct

