import NR15.Tier.LlDay
import NR15.Tier.LmDay
import NR15.Tier.KwDay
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
variable {mk₀ : NR15.Chart.Marks F}

variable {p₁ : Pitch} {solver₁ : Book.Solver F} {u₃ : ℕ} {f₂ : Part F n}
  {c₀ : Mem ℕ} {j₁ : ℕ} {Δ₁ : Set (Fin n)}
variable {D₁ : I → Act F n} {log₁ : Binder F} {X : Finset (Fin n)}
variable {ex : NR15.Exception.Solver.{ug} F}

open NR15.Flag.StaticCost
variable {B₀ : ℕ}

open NR15.Tenure
variable {deck₀ : Stairs.Deck F} {clocks E₃ : Mem ℕ}
  {ms₀ : Stairs.Maps} {r₀ : Result F} {x₄ : Storage F}


set_option maxHeartbeats 2300000 in
theorem descend
    (init : x₄.1.1 = liveAt f log side)
    (w : RunAt p₁ 0 clocks t₀ A' (markedCost w₁ (oldMark p x₄.2.2.1)) dist u₀ D₀ J S log
      side j₀ f x₄.1.2.1 x₄.1.2.2 x₄.2.2.2)
    (read : oldMark p x₄.2.1 = J)
    (sz : Size p₁ n p m₀)
    (ha : 0 < p₁.a)
    (c : 4*p₁.a+14 ≤ B₀) (m : p₁.H ≤ B₀*p₁.width 0)
    (v : p₁.H ≤ B₀*B₀) (b : p₁.far 0+2 ≤ B₀)
    (bound : x₄.1.2.2 0 ≤ p₁.H*p₁.H/4)
    (valid : p₁.Valid) (fresh : NR15.Tenure.Fresh p₁.P p₁.d clocks)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (dt : 0 < δ₀)
    (roof : Roof.Solves δ₀ solver₁ R) :
    let y := once ex solver solver₁ p₁ n p m₀ x₄
    let k₁ := fee solver₁ p₁ n p x₄
    Safe ex solver solver₁ R δ₀ p₁ n p m₀ B₀ x₄ ∧ k₁ ≤ 2*p₁.rows ∧
      if y.1 then Won p₁ clocks t₀ A' w₁ dist u₀ D₀ J S j₀ x₄ y.2 k₁
      else y.2 = x₄ ∧ k₁ = 0 ∧ Failed t₀ A' w₁ dist u₀ D₀ J S f x₄.2.2.1 := by
  have start : AtStart p₁ (x₄.1.2.2 0) clocks t₀ A' w₁ dist u₀ D₀ J S log side j₀ f x₄.2.1 x₄.2.2.1 :=
    ⟨w.work.live,read,w.work.usable valid fresh (Nat.zero_le _),w.work.safe⟩
  have q := direct_tag (ex:=ex) sz start w.tag c iss hs dt roof
  have same : entryAt f log side x₄.2.1 x₄.2.2.1 = source x₄ := by
    unfold source entryAt; rw [init]
  dsimp only at q
  rw [same] at q
  obtain ⟨a₁,a₂⟩ := q
  have l : j₀+1 ≤ 10*(p₁.H*p₁.H) := by
    have := w.work.limit bound
    have := sz.lim.hinge
    have := Nat.mul_pos (show 0 < p₁.H by omega) (show 0 < p₁.H by omega)
    omega
  refine ⟨⟨j₀,a₁,package_cost sz dt c m v b l a₁.1.2.1⟩,a₁.1.2.1,?_⟩
  dsimp only [once,execute]
  dsimp only [Tagged,run] at a₂
  by_cases hit : (scan solver₁ n p p₁.N p₁.H p₁.a p₁.b (p₁.width 0) (source x₄)).1 = true
  · erw [ite_eq_left hit,ite_eq_left hit] at a₂ ⊢
    exact commit w ha a₂
  erw [ite_eq_right hit,ite_eq_right hit] at a₂ ⊢
  exact ⟨rfl,a₂.2⟩

end NR15.Root.Solo.Direct
