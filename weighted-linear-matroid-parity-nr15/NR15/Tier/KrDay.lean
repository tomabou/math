import NR15.Tier.KqDay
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

variable {rr : ι → Pivot.Receipt F}
section
variable (fees₀ : ∀ i, Bill δ₀ (ns i) (ps i) (Ns i) (Hs i) (as₀ i) (Ms i) (levels i) (ks i)
  (js i) (vs i) (T i))
include fees₀


variable [∀ i, NeZero (ns i)] {us : ι → Cargo.Platform F}
  {sets : ∀ i, Set (Fin (ns i))}
  (dt : 0 < δ₀)
  (st : ∀ i, ticket ex solver δ₀ (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i)
    1 (levels i) (ks i) (24*ks i+8) (vs i) (us i) (os i) (os₁ i) (sets i))
include dt st

theorem priced_station
    (input : Paid F inp (fun i => pack (ns i) (ds i) (ps i) (ms i) (Ns i) (Hs i) (as₀ i)
      (bs i) (Ms i) (levels i) (xs i)) T)
    (u : Paid F inp us T) :
    Paced F inp (fun i => station (ns i) (ds i) (Ns i) (Hs i) (as₀ i) (us i)) T
      (fun i => logFactor (36*Ns i)) := by
  have f : Fixed F (fun y : Record F × Cargo.Platform F =>
    NR15.Flag.Macro.input y.1.1.1 y.1.1.2.1 y.1.2.1.1 y.1.2.1.2.1 1 y.1.2.1.2.2.1 y.2.marks
      y.2.tape.1 y.2.preview y.2.tape.1.board.2.2 y.2.tape.2.1 y.2.tape.2.2 y.2.address
      y.2.signs₁ y.2.labels) := by circuit
  have g := NR15.Flag.Macro.paced_station dt (fun i => (st i).1)
    (fun i => (us i).tape.1.board.2.2)
  have r := (g.mono (fun i => (fees₀ i).station)).cap
    (P:=fun i => logFactor (36*Ns i)) (fun i => logFactor_mono (by omega))
  exact (((input.pair u).thenFixed f (sufficient fees₀)).paced _).seq r.fst

theorem priced_supply
    (input : Paid F inp (fun i => pack (ns i) (ds i) (ps i) (ms i) (Ns i) (Hs i) (as₀ i)
      (bs i) (Ms i) (levels i) (xs i)) T)
    (u : Paid F inp us T) (x : Paid F inp os T) (y : Paid F inp os₁ T) :
    Paced F inp (fun i => Relaunch.supply (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i)
      (bs i) (Ms i) 1 0 (levels i) (station (ns i) (ds i) (Ns i) (Hs i) (as₀ i) (us i))
      (us i).address (us i).signs₁ (us i).labels (os i) (os₁ i)) T (fun i => logFactor (36*Ns i)) := by
  have f : Fixed F (fun q : (Record F × Cargo.Platform F × Mem Bool × Mem Bool) × Pivot.Scroller F =>
    Relaunch.supply q.1.1.1.1 q.1.1.1.2.1 q.1.1.1.2.2.1 q.1.1.2.1.1 q.1.1.2.1.2.1
      q.1.1.2.1.2.2.1 q.1.1.2.1.2.2.2.1 q.1.1.2.1.2.2.2.2.1 1 0 q.1.1.2.1.2.2.2.2.2
      q.2 q.1.2.1.address q.1.2.1.signs₁ q.1.2.1.labels q.1.2.2.1 q.1.2.2.2) := by circuit
  have e := priced_station fees₀ dt st input u
  have g := (input.pair (u.pair (x.pair y))).paced (fun i => logFactor (36*Ns i))
  exact (g.pair e).thenFixed f (sufficient fees₀)

set_option maxHeartbeats 280000 in
theorem priced_corrected
    (hg : HotSolves solver)
    (input : Paid F inp (fun i => pack (ns i) (ds i) (ps i) (ms i) (Ns i) (Hs i) (as₀ i)
      (bs i) (Ms i) (levels i) (xs i)) T)
    (u : Paid F inp us T) (x : Paid F inp os T) (y : Paid F inp os₁ T) :
    Paced F inp (fun i => corrected ex solver (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i)
      (bs i) (Ms i) 1 (levels i) (us i) (os i) (os₁ i)) T (fun i => logFactor (36*Ns i)) := by
  have a := priced_supply fees₀ dt st input u x y
  have b₀ := Relaunch.paced_clean (T:=T) (ns:=ns) (ds:=ds) (ps:=ps) (Ns:=Ns) (Hs:=Hs)
    (as₀:=as₀) (bs:=bs) (Ms:=Ms) (Rs:=fun _ => 1) (ts:=fun _ => 0) (times:=fun _ => 0)
    (levels:=levels) (ks:=ks) (Ls:=fun i => 24*ks i+8)
    (xs:=fun i => station (ns i) (ds i) (Ns i) (Hs i) (as₀ i) (us i))
    (us:=fun i => (us i).address) (hs:=fun i => (us i).signs₁)
    (az:=fun i => (us i).labels) (os:=os) (ys:=os₁)
    ex (fun i => (st i).2) hg dt (fun i => (fees₀ i).width)
    (fun i => (fees₀ i).clean) (fun i => (fees₀ i).final)
  unfold corrected
  exact a.seq b₀

end

end NR15.Root.Solo.Direct
