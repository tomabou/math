import NR15.Tier.KoDay
import NR15.Marks.Fees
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


section
variable (fees₀ : ∀ i, Bill δ₀ (ns i) (ps i) (Ns i) (Hs i) (as₀ i) (Ms i) (levels i) (ks i)
  (js i) (vs i) (T i))
include fees₀

theorem sufficient : Budget T := fun i => soap_one.trans (fees₀ i).clean

theorem pairs : ∀ i, (ps i:ℝ) ≤ T i := fun i =>
  (Nat.cast_le.mpr (fees₀ i).names).trans (soap_small.trans (fees₀ i).clean)

theorem cap_rows : ∀ i, (ns i:ℝ) ≤ T i := fun i =>
  (Nat.cast_le.mpr (fees₀ i).width).trans (soap_small.trans (fees₀ i).clean)

theorem live_paid (n : Paid F inp ns T) (p : Paid F inp ps T)
    (x : Paid F inp xs T) :
    Paid F inp (fun i => visibleAt (ns i) (ps i) (xs i)) T := by
  let Z := fun i => covering (ns i) (ps i) (xs i).1.2.2.1
  have z : Fixed F (fun x : ℕ × ℕ × Addr => covering x.1 x.2.1 x.2.2) := by circuit
  have a := sufficient fees₀
  exact ((n.pair (p.pair x.fst.snd.snd.fst)).thenFixed z a).seq (Branched.paid_bits F Z a
    (pairs fees₀) (fun i => by
      change ((0:ℕ):ℝ) ≤ _
      simpa using le_trans (by norm_num : (0:ℝ) ≤ 1) (a i)) (cap_rows fees₀))

theorem index_paid (n : Paid F inp ns T) (p : Paid F inp ps T)
    (x : Paid F inp xs T) (w : ∀ i, (xs i).1.1.1.width = ns i) :
    Paid F inp (fun i => indexed (ns i) (ps i) (xs i)) T := by
  have r : Fixed F (fun y : (Shelf F × Mem Bool × Mem ℕ) × ℕ =>
      if y.1.2.1 y.2 then y.1.1.owner y.2 else y.1.2.2 y.2) := by circuit
  have z := x.fst.fst.fst
  have v := live_paid fees₀ n p x
  exact (z.pair (v.pair x.fst.snd.snd.snd.snd.fst)).seq
    ((show Fixed F (fun y : Shelf F × Mem Bool × Mem ℕ => y.1.width) by circuit).payTab
      (Fixed.num 0) r _ (sufficient fees₀) (fun i =>
        (Nat.cast_le.mpr (w i).le).trans (cap_rows fees₀ i)))

theorem trial_paid (dt : 0 < δ₀)
    (v : ∀ i, Pivot.Ready δ₀ solver₁ R (xs i).1.1 (Ns i) (Hs i) (as₀ i) (bs i) (Ms i)
      (indexed (ns i) (ps i) (xs i)) (visibleAt (ns i) (ps i) (xs i)) (ks i))
    (w : ∀ i, (xs i).1.1.1.width = ns i) (ms ds : ι → ℕ) :
    Paid F (fun i => pack (ns i) (ds i) (ps i) (ms i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i)
      (levels i) (xs i))
      (fun i => scan solver₁ (ns i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i) (xs i)) T := by
  let X := fun i => pack (ns i) (ds i) (ps i) (ms i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i)
      (levels i) (xs i)
  have h := Paid.input (F:=F) (a:=X) (T:=T)
  have y := h.snd.fst
  have x := h.snd.snd
  have a := y.fst.pair (y.snd.fst.pair (y.snd.snd.fst.pair
    (y.snd.snd.snd.fst.pair y.snd.snd.snd.snd.fst)))
  have v₀ := live_paid fees₀ h.fst.fst h.fst.snd.snd.fst x
  have u := index_paid fees₀ h.fst.fst h.fst.snd.snd.fst x w
  exact ((x.fst.fst.pair a).pair (u.pair v₀)).seq ((Pivot.paid_trial dt v).mono (fun i => (fees₀ i).trial))

theorem marked_paid (p : Paid F inp ps T) (x : Paid F inp xs T) (y : Paid F inp ys T) :
    Paid F inp (fun i => (newJ (ps i) (xs i) (ys i),newO (ps i) (xs i) (ys i))) T := by
  have e := sufficient fees₀
  have z := x.snd.fst
  have f : Paid F inp (fun i => (xs i).1.1.1.cut) T :=
    x.thenFixed (f:=fun x : Entry F => x.1.1.1.cut) (by circuit) e
  have j := NR15.Marks.pay_replace e p (pairs fees₀) x.fst.snd.snd.fst z y.snd.snd f
  have all := (show Fixed F (fun _ : ℕ => fun _ : ℕ => true) by circuit).paid ps e
  exact j.pair (NR15.Marks.pay_notify e p (pairs fees₀) z j x.snd.snd (p.seq all))
end

end NR15.Root.Solo.Direct

