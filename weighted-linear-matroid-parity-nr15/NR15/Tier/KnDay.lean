import NR15.Tier.KmDay
import NR15.Flag.RatesEnvelope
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


def amount (solve : Book.Solver F) (n p N H a b M : ℕ) (x : Entry F) :=
  (NR53.Recovery.Mid.Fir.labels n (scan solve n p N H a b M x)).card

def Clock (n j : ℕ) (d : Binder F) := ∀ (z : Mem ℕ) (b : Flip.Board F),
    ((Binder.order (d,z,b)).prior.route.1:ℝ) ≤ Ledger.allowance n j ∧
    ((Binder.order (d,z,b)).1.2.1.1:ℝ) ≤ Ledger.allowance n j ∧
    (Binder.order (d,z,b)).work ≤ Ledger.allowance n j

def priceOK (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (solve : Book.Solver F) (R : ℕ) (δ : ℝ)
    (n d p m₀ N H a b M b₁ B₀ j₀ : ℕ) [NeZero n] (x : Entry F) : Prop :=
  let k₁ := amount solve n p N H a b M x
  let ans := scan solve n p N H a b M x
  (x.1.1.1.width = n ∧ k₁ ≤ 2*d ∧ Clock n j₀ x.1.2.1) ∧
  Pivot.Ready δ solve R x.1.1 N H a b M (indexed n p x) (visibleAt n p x) k₁ ∧
  (ans.1 = true → Charged ex solver δ n d p m₀ N H a b M b₁ k₁
    (StaticCost.quot H B₀ (24*k₁+8)) j₀ x ans)

def Failed (t : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F m₀ p) (w : Fin p → ℤ) (dist : Prices m₀ l)
    (u : Parent F I n k (mates (layout t))) (D₀ : I → Act F n)
    (J : Selection p) (S : Selection m₀) (g : Part F n) (o₀ : Mem Bool) : Prop :=
  let w₀ := markedCost w (oldMark p o₀)
  ∃ K, Completed A K S ∧ account w₀ dist K S 0 = account w₀ dist J S (u.due D₀) ∧
    VisibleEq (layout t) g.shape J K ∧ Exhausted A w₀ dist K S

def Decision (h : Pitch) (i : ℕ) (t : Reprice.Task (Ordinary.Name p S₀) n)
    (A : Mat F m₀ p) (w : Fin p → ℤ) (dist : Prices m₀ l)
    (u : Parent F I n k (mates (layout t))) (D₀ : I → Act F n)
    (J : Selection p) (S : Selection m₀) (j : ℕ) (g : Part F n)
    (x : Entry F) (out : Output F) (m : Stairs.Maps) (k₁ : ℕ) : Prop :=
  if out.1 then Advanced h i t A w dist u D₀ J S j g x.2.2 out.2 m k₁
  else out.2 = x ∧ k₁ = 0 ∧ Failed t A w dist u D₀ J S g x.2.2

set_option maxHeartbeats 1800000 in
theorem direct
    (sz : Size p₁ n p m₀)
    (start : AtStart p₁ u₃ c₀ t₀ A' w₁ dist u₀ D₀ J S log side j₀ f x₀ o₀)
    (b : 4*p₁.a+14 ≤ B₀)
    (iss : Uncut.Issuer F) (hs : HotSolves solver) (dt : 0 < δ₀)
    (roof : Roof.Solves δ₀ solver₁ R) :
    let x := entryAt f log side x₀ o₀
    let k₁ := amount solver₁ n p p₁.N p₁.H p₁.a p₁.b (p₁.width 0) x
    let out := run ex solver solver₁ n p₁.rows p m₀ p₁.N p₁.H p₁.a p₁.b (p₁.width 0)
      (p₁.far 0+2) x
    priceOK ex solver solver₁ R δ₀ n p₁.rows p m₀ p₁.N p₁.H p₁.a p₁.b (p₁.width 0)
      (p₁.far 0+2) B₀ j₀ x ∧
    Decision p₁ u₃ t₀ A' w₁ dist u₀ D₀ J S j₀ f x out
      (steps n p₁.rows p m₀ p₁.N p₁.H p₁.a p₁.b (p₁.width 0) x
        (scan solver₁ n p p₁.N p₁.H p₁.a p₁.b (p₁.width 0) x)) k₁ := by
  have fr := start.1
  have sg := regular_day fr sz.room
  have cv := Direct.coverage sg.seats fr.given.names
  have ver := sg.trial cv fr.given.initial dt roof
  have pay := sg.scan.ready (interface sg.seats sg.scan.ok cv fr.given.initial sg.scene.outside) dt roof
  let x := entryAt f log side x₀ o₀
  let ans := scan solver₁ n p p₁.N p₁.H p₁.a p₁.b (p₁.width 0) x
  let k₁ := amount solver₁ n p p₁.N p₁.H p₁.a p₁.b (p₁.width 0) x
  dsimp only [priceOK,Decision,run]
  by_cases good : ans.1 = true
  · have sig := sg.trialEcho cv fr.given.initial dt roof good
    have fee := StaticCost.adjusted (K:=24*k₁+8) (show 1 ≤ p₁.H by
      have := sz.lim.hinge; omega) b
    obtain ⟨ch,s,q⟩ := win (ex:=ex) sz start ver sig good fee iss hs dt
    exact ⟨⟨⟨fr.ready.ok.width,q,sg.bound.2.2.time⟩,pay,fun _ => ch⟩,by
      rw [ite_eq_left good,ite_eq_left good]
      exact s⟩
  have z : k₁ = 0 := failed_size solver₁ _ n good
  refine ⟨⟨⟨fr.ready.ok.width,z.le.trans (Nat.zero_le _),sg.bound.2.2.time⟩,pay,
    fun e => (good e).elim⟩,?_⟩
  rw [ite_eq_right good,ite_eq_right good]
  exact ⟨rfl,z,sg.failure ver good⟩

end NR15.Root.Solo.Direct

