import NR15.Tier.KvDay
import NR15.Flag.ShuttleKey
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
  {κ η : Replace.Packet F}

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
variable {B₀ : ℕ} {x : Entry F}

open NR15.Run
open NR15.Flag.StaticCost
variable {T₀ : ℝ}

variable {ns ds ps ms Ns Hs as₀ bs Ms rs levels ks vs js : ι → ℕ}
  {xs : ι → Entry F} {ys : ι → Packing.Choice} {zs : ι → Cargo.Dispatch F}
  {os os₁ xs₁ : ι → Mem Bool} {B₁ : Type} {inp : ι → B₁}

open NR15.Tenure
variable {deck₀ : Stairs.Deck F} {clocks E₃ : Mem ℕ} {mk₀ : NR15.Chart.Marks F}


abbrev Request (F : Type) := Pitch.Key × ℕ × ℕ × ℕ × Storage F

def request (h : Pitch) (n p m : ℕ) (x : Storage F) : Request F := (h.key,n,p,m,x)

def once (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (solve : Book.Solver F) (h : Pitch) (n p m : ℕ) [NeZero n] (x : Storage F) :=
  execute ex solver solve n h.rows p m h.N h.H h.a h.b (h.width 0) (h.far 0+2) x

def fee (solve : Book.Solver F) (h : Pitch) (n p : ℕ) (x : Storage F) :=
  amount solve n p h.N h.H h.a h.b (h.width 0) (source x)

def cost (δ : ℝ) (solve : Book.Solver F) (h : Pitch) (n p B : ℕ) (x : Storage F) :=
  regular δ h.N h.H (h.width 0) B (fee solve h n p x)

def Safe (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (solve : Book.Solver F) (R : ℕ) (δ : ℝ) (h : Pitch) (n p m B : ℕ) [NeZero n] (x : Storage F) :=
  ∃ j, priceOK ex solver solve R δ n h.rows p m h.N h.H h.a h.b (h.width 0) (h.far 0+2)
      B j (source x) ∧
    Bill δ n p h.N h.H h.a (h.width 0) (h.far 0+2) (fee solve h n p x) j
      (StaticCost.quot h.H B (24*fee solve h n p x+8)) (cost δ solve h n p B x)

def preload (x : Request F) :=
  let h := Pitch.ofKey x.1
  input x.2.1 h.rows x.2.2.1 x.2.2.2.1 h.N h.H h.a h.b (h.width 0) (h.far 0+2) x.2.2.2.2

theorem fixed_preload : Fixed F (preload (F:=F)) := by
  change Fixed F (fun x : Request F => preload x)
  simp only [preload,Pitch.width,Pitch.far,Nat.mul_zero,Nat.sub_zero,
    Pitch.b,Pitch.ofKey]
  circuit

set_option maxHeartbeats 1100000 in
theorem pay {us₀ : ι → Storage F} {hs₀ : ι → Pitch} [∀ i, NeZero (ns i)]
    (dt : 0 < δ₀) (hg : HotSolves solver)
    (v : ∀ i, Safe ex solver solver₁ R δ₀ (hs₀ i) (ns i) (ps i) (ms i) (vs i) (us₀ i)) :
    Paced F (fun i => request (hs₀ i) (ns i) (ps i) (ms i) (us₀ i))
      (fun i => once ex solver solver₁ (hs₀ i) (ns i) (ps i) (ms i) (us₀ i))
      (fun i => cost δ₀ solver₁ (hs₀ i) (ns i) (ps i) (vs i) (us₀ i))
      (fun i => logFactor (36*(hs₀ i).N)) := by
  unfold Safe at v
  choose j w using v
  have b := sufficient (fun i => (w i).2)
  let x := fun i => request (hs₀ i) (ns i) (ps i) (ms i) (us₀ i)
  have q := priced dt hg (fun i => (w i).1) (fun i => (w i).2)
  exact ((fixed_preload.paid x b).paced _).seq q

end NR15.Root.Solo.Direct

