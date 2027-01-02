import NR15.Tier.LjDay
import NR15.Tier.KuDay
import NR15.Stairs.Advance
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


def Won (h : Pitch) (clocks : Mem ℕ) (t : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F m₀ p) (w : Fin p → ℤ) (dist : Prices m₀ l)
    (u : Parent F I n k (mates (layout t))) (D₀ : I → Act F n)
    (J : Selection p) (S : Selection m₀) (j : ℕ)
    (x out : Storage F) (k₁ : ℕ) : Prop :=
  let J' := oldMark p out.2.1
  let o₀ := oldMark p x.2.2.1
  let o₁ := oldMark p out.2.2.1
  ∃ (e : Fin n ≃ Fin n) (v : Parent F I n k (mates (layout (shift e t))))
    (D' : I → Act F n) (z : Part F n) (S' : Selection m₀),
    z.actual = out.1.1.1 ∧
    RunAt h 0 clocks (shift e t) A (markedCost w o₁) dist v D' J' S'
      out.1.1.2.1 out.1.1.2.2 (j+1) z out.1.2.1 out.1.2.2 out.2.2.2 ∧
    out.1.2.2 = NR15.Payments.Stack.direct x.1.2.2 ∧
    AgreeOn (shift e t) J J' z.shape.hidden ∧
    account (markedCost w o₀) dist J' S' (v.due D') =
      account (markedCost w o₀) dist J S (u.due D₀) ∧
    S' ⊆ S ∧ S'.card+2 = S.card ∧ o₁ = align J' o₀ (Tail.changed J J') ∧
    k₁ ≤ 2*distance J J' + 2*((2*(h.H*h.H))/h.a)

set_option maxHeartbeats 1200000 in
theorem commit
    (run : RunAt p₁ 0 clocks t₀ A' (markedCost w₁ (oldMark p x₄.2.2.1)) dist u₀ D₀ J S log
      side j₀ f x₄.1.2.1 x₄.1.2.2 x₄.2.2.2)
    (ha : 0 < p₁.a)
    (w : Forward p₁ (x₄.1.2.2 0) t₀ A' w₁ dist u₀ D₀ J S j₀ f x₄.2.2.1 r₀.1 r₀.2.1 k₁ r₀.2.2) :
    Won p₁ clocks t₀ A' w₁ dist u₀ D₀ J S j₀ x₄ (issued n x₄ r₀) k₁ := by
  obtain ⟨e,v,D',z,S',eq,mapped,fr,tag,agree,mv,logs,ac,sub,num,align₁,lim⟩ := w
  refine ⟨e,v,D',z,S',eq,⟨⟨fr,?_,?_⟩,tag,?_⟩,rfl,?_,ac,sub,num,align₁,?_⟩
  · refine run.work.chain.advance mv (Nat.zero_le _) mapped Pitch.Enough.refl ?_
    intro j l _
    change _ ≤ NR15.Payments.Stack.direct _ j
    rw [NR15.Payments.Stack.direct_else _ (by omega : j ≠ 0)]
  · simpa only [issued,NR15.Payments.Stack.direct_here] using logs
  · exact run.inner.advance mapped mv.duration.hidden agree
  · intro l g
    rw [mv.duration.hidden,shift_leg,e.apply_symm_apply] at g
    exact agree _ g
  have card : Fintype.card I ≤ (2*(p₁.H*p₁.H))/p₁.a := by
    rw [Nat.le_div_iff_mul_le ha]
    exact (Stowed.ready run.work.live.ready).group_mass run.work.live.config.stock
  exact lim.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ card) _)

end NR15.Root.Solo.Direct
