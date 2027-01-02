import NR15.Tier.KpDay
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

variable {ns ds ps ms Ns Hs as₀ bs Ms rs levels ks vs js : ι → ℕ}
  {xs : ι → Entry F} {ys : ι → Packing.Choice} {zs : ι → Cargo.Dispatch F}
  {os os₁ xs₁ : ι → Mem Bool} {B₁ : Type} {inp : ι → B₁}

variable {rr : ι → Pivot.Receipt F}
section
variable (fees₀ : ∀ i, Bill δ₀ (ns i) (ps i) (Ns i) (Hs i) (as₀ i) (Ms i) (levels i) (ks i)
  (js i) (vs i) (T i))
include fees₀


theorem receipt_paid (dt : 0 < δ₀)
    (v : ∀ i, Pivot.Ordered (Ns i) (Hs i) (as₀ i) (bs i) (Ms i) (vs i) (ks i+2)
      (Pivot.call (xs i).1.1 (Ns i) (Hs i) (as₀ i) (Ms i) (ys i).2.2 (ys i).2.1) (rr i))
    (n : Paid F inp Ns T) (h : Paid F inp Hs T) (a : Paid F inp as₀ T) (m : Paid F inp Ms T)
    (x : Paid F inp xs T) (y : Paid F inp ys T) : Paid F inp rr T := by
  have f : Fixed F (fun z : ℕ × ℕ × ℕ × ℕ × Entry F × Packing.Choice =>
    Pivot.call z.2.2.2.2.1.1.1 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.2.2.2
      z.2.2.2.2.2.2.1) := by circuit
  exact ((n.pair (h.pair (a.pair (m.pair (x.pair y))))).thenFixed f (sufficient fees₀)).seq
    ((Pivot.ordered dt v).mono (fun i => (fees₀ i).pivot))

theorem prior_paid
    (v : ∀ i, Clock (ns i) (js i) (xs i).1.2.1)
    (x : Paid F inp xs T) (r : Paid F inp rr T) :
    Paid F inp (fun i => Binder.modify ((xs i).1.2.1,(rr i).1.1.owner,(rr i).2)) T := by
  have d := r.fst.fst.thenFixed (f:=fun z : Shelf F => z.owner) (by circuit) (sufficient fees₀)
  exact (x.fst.snd.fst.pair (d.pair r.snd)).seq
    (Binder.pay_modify _ (sufficient fees₀) fun i =>
      let t := v i (rr i).1.1.owner (rr i).2
      let k := (fees₀ i).prior
      ⟨t.1.trans k,t.2.1.trans k,t.2.2.trans k⟩)

theorem paid_migrate
    (v : ∀ i, Clock (ns i) (js i) (xs i).1.2.1)
    (file : ∀ i, Pivot.Filed (rr i).1 (Ns i) (Hs i) (as₀ i) (bs i) (Ms i))
    (input : Paid F inp (fun i => pack (ns i) (ds i) (ps i) (ms i) (Ns i) (Hs i) (as₀ i)
      (bs i) (Ms i) (levels i) (xs i)) T)
    (y : Paid F inp ys T) (r : Paid F inp rr T) :
    Paid F inp (fun i => migrate (ns i) (ds i) (ps i) (ms i) (Ns i) (Hs i) (as₀ i)
      (bs i) (Ms i) (xs i) (ys i) (rr i)) T := by
  have u : Paid F inp xs T := input.snd.snd
  have q := input.fst
  have z := (r.fst.pair (q.fst.pair (q.snd.snd.fst.pair u.fst.snd.snd.fst))).seq
    (paid_rinse file (fun i => (fees₀ i).width) (fun i => (fees₀ i).names)
      (fun i => (fees₀ i).clean) _)
  have g := prior_paid fees₀ v u r
  have f : Fixed F (fun w : Record F × Packing.Choice × Pivot.Scroller F × Binder F =>
    dispatchAt w.1.1.1 w.1.1.2.1 w.1.2.1.1 w.1.2.1.2.1 w.1.2.1.2.2.1
      w.1.2.1.2.2.2.1 w.1.2.1.2.2.2.2.1 w.2.2.1 w.2.2.2 w.1.1.2.2.2
      w.1.2.2.1.2.2 w.2.1.2.2) := by circuit
  exact (input.pair (y.pair (z.pair g))).thenFixed f (sufficient fees₀)

end

end NR15.Root.Solo.Direct

