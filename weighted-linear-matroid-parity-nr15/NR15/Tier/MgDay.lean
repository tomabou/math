import NR15.Tier.MfDay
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
variable {mk₀ : NR15.Chart.Marks F}

open NR15.Tenure NR15.Marks NR15.Flag.Lookahead
variable {deck₀ : Stairs.Deck F} {clocks clocks₁ E₃ : Mem ℕ}
  {ex : NR15.Exception.Solver.{ug} F} {X Y₀ : Selection p} {gate : Set (Fin n) → Prop}
  {p₁ : Pitch} {L₁ L₂ T₁ t₁ B₀ u₃ : ℕ}

open NR15.Flag.StaticCost NR15.Run
variable {x₄ : Direct.Storage F} {j₁ : Mem Bool} {T₀ : ℕ}

variable {ns ps is₀ ks Ls Bs Ts : ι → ℕ} {hs₀ : ι → Pitch}
    {xs : ι → Direct.Storage F} {os js z₀ : ι → Mem Bool}
    {B₁ : Type} {inp : ι → B₁}


set_option maxHeartbeats 1900000 in
theorem priced_run [∀ i, NeZero (ns i)]
    (dt : 0 < δ₀) (hg : HotSolves solver)
    (st₀ : ∀ i, Permit ex solver δ₀ (hs₀ i) (ns i) (ps i) (is₀ i) (Bs i) (ks i) (Ls i)
      (xs i) (os i))
    (size : ∀ i, price δ₀ (hs₀ i) (is₀ i) (Bs i) (ks i) (Ls i) ≤ T i)
    (keys : Paid F inp (fun i => (hs₀ i).key) T) (n : Paid F inp ns T) (p : Paid F inp ps T)
    (st : Paid F inp is₀ T) (x : Paid F inp xs T) (o : Paid F inp os T) :
    Paced F inp (fun i => runIf ex solver (hs₀ i) (ns i) (ps i) (is₀ i) (xs i) (os i))
      T (fun i => logFactor (36*(hs₀ i).N)) := by
  let Q := fun i => logFactor (36*(hs₀ i).N)
  have cond := fun i => (st₀ i).1
  have small (i) := ((cond i).soap dt).trans (size i)
  have toll (i) := ((cond i).fee dt).trans (size i)
  have b : Budget T := fun i => soap_one.trans (small i)
  have sz (i) : (ps i:ℝ) ≤ T i :=
    (Nat.cast_le.mpr ((cond i).scale.names.trans (cond i).small)).trans (soap_small.trans (small i))
  have run := (priced_loan cond small keys n p st x o).paced Q
  have g := run.seq (Relaunch.paced_clean (T:=T) (ns:=ns) (ds:=fun i => (hs₀ i).rows) (ps:=ps)
    (Ns:=fun i => (hs₀ i).N) (Hs:=fun i => (hs₀ i).H) (as₀:=fun i => (hs₀ i).a)
    (bs:=fun i => (hs₀ i).b) (Ms:=fun i => (hs₀ i).width (is₀ i+1))
    (Rs:=fun i => (hs₀ i).width (is₀ i)) (ts:=fun i => (hs₀ i).depth (is₀ i+1))
    (times:=fun i => (hs₀ i).span (is₀ i)) (levels:=fun i => (hs₀ i).far (is₀ i)+4)
    (ks:=ks) (Ls:=Ls) (xs:=fun i => (xs i).1.1.1)
    (us:=fun i => (xs i).1.1.2.2.1) (hs:=fun i => (xs i).1.1.2.2.2.1)
    (az:=fun i => (xs i).1.1.2.2.2.2.1) (os:=fun i => (xs i).2.2.1) (ys:=os)
    ex (fun i => (st₀ i).2) hg dt (fun i => (cond i).small) small toll)
  have d := run.seq ((Direct.paced_detour (ex:=ex) (ns:=ns) (ds:=fun i => (hs₀ i).rows) (ps:=ps)
    (Ns:=fun i => (hs₀ i).N) (Hs:=fun i => (hs₀ i).H) (as₀:=fun i => (hs₀ i).a)
    (bs:=fun i => (hs₀ i).b) (Ms:=fun i => (hs₀ i).width (is₀ i+1))
    (Rs:=fun i => (hs₀ i).width (is₀ i)) (ts:=fun i => (hs₀ i).depth (is₀ i+1))
    (times:=fun i => (hs₀ i).span (is₀ i)) (levels:=fun i => (hs₀ i).far (is₀ i)+4)
    (ks:=ks) (Ls:=Ls) (xs:=fun i => (xs i).1.1.1)
    (us:=fun i => (xs i).1.1.2.2.1) (hs:=fun i => (xs i).1.1.2.2.2.1)
    (az:=fun i => (xs i).1.1.2.2.2.2.1) (os:=fun i => (xs i).2.2.1) (ys:=os)
    (fun i => (st₀ i).2) hg dt).mono toll)
  have pp := p.paced Q
  have u := x.fst.fst.snd.snd.fst.paced Q
  have y := x.snd.fst.paced Q
  have mk := x.snd.snd.snd.paced Q
  have z₀ := (pp.pair (u.pair (y.pair (d.fst.pair mk)))).thenPaid
    (NR15.Chart.paid_polar _ b sz)
  have z := (pp.pair (u.pair (y.pair (d.snd.pair z₀)))).thenPaid
    (NR15.Chart.paid_adjusted _ b sz)
  exact ((g.pair (x.fst.fst.snd.paced Q)).pair (x.fst.snd.paced Q)).pair (y.pair ((o.paced Q).pair z))

end NR15.Root.Solo.Restore
