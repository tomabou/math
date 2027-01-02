import NR15.Tier.MiDay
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


/-- A skipped reprice only uses the linear scan of the masks. -/
def Admitted (ex : NR15.Exception.Solver.{ug} F) (solver : Sparse.Input F → Sparse.Stage F)
    (δ : ℝ) (h : Pitch) (n p i T B k L : ℕ) [NeZero n] (x₀ j₁ : Mem Bool) (x : Direct.Storage F) :=
  (Shape h.N h.H (h.width (i+1)) ∧ p ≤ h.N) ∧
  (T < eligible p x₀ j₁ x.2.2.1 → Permit ex solver δ h n p i B k L x (inspect p T x₀ j₁ x.2.2.1))

private theorem paid_inspect (b : Budget T) (a : Paid F inp ps T) (u : ∀ i, (ps i:ℝ) ≤ T i)
    (t : Paid F inp Ts T) (x : Paid F inp os T) (j : Paid F inp js T)
    (z : Paid F inp z₀ T) :
    Paid F inp (fun i => inspect (ps i) (Ts i) (os i) (js i) (z₀ i)) T := by
  have m : Paid F inp (fun _ _ => true : ι → Mem Bool) T :=
    a.thenFixed (show Fixed F (fun _ : ℕ => (fun _ : ℕ => true)) by circuit) b
  have g : Fixed F (fun s : ℕ × ℕ × Mem Bool × Mem Bool =>
      if s.1 < s.2.1 then s.2.2.1 else s.2.2.2) := by circuit
  exact (t.pair ((pay_eligible b a u x j z).pair
    ((pay_notify b a u x j z m).pair z))).thenFixed g b


set_option maxHeartbeats 1700000 in
theorem pay_if [∀ i, NeZero (ns i)]
    (dt : 0 < δ₀) (hg : HotSolves solver)
    (v : ∀ i, Admitted ex solver δ₀ (hs₀ i) (ns i) (ps i) (is₀ i) (Ts i) (Bs i) (ks i) (Ls i)
      (os i) (js i) (xs i)) :
    Paced F (fun i => request (hs₀ i) (ns i) (ps i) (is₀ i) (Ts i) (os i) (js i) (xs i))
      (fun i => apply ex solver (hs₀ i) (ns i) (ps i) (is₀ i) (Ts i) (os i) (js i) (xs i))
      (fun i => tariff δ₀ (hs₀ i) (is₀ i) (Bs i) (ks i) (Ls i)
        (Ts i < eligible (ps i) (os i) (js i) (xs i).2.2.1))
      (fun i => logFactor (36*(hs₀ i).N)) := by
  let X := fun i => request (hs₀ i) (ns i) (ps i) (is₀ i) (Ts i) (os i) (js i) (xs i)
  let hot := fun i => Ts i < eligible (ps i) (os i) (js i) (xs i).2.2.1
  let T := fun i => tariff δ₀ (hs₀ i) (is₀ i) (Bs i) (ks i) (Ls i) (hot i)
  let Q := fun i => logFactor (36*(hs₀ i).N)
  have small (i) : Relaunch.soap (hs₀ i).N (hs₀ i).H ≤ T i := by
    unfold T tariff
    split
    next q => exact ((v i).2 q).1.soap dt
    exact soap_bound (v i).1.1 dt
  have b : Budget T := fun i => soap_one.trans (small i)
  have sz (i) : (ps i:ℝ) ≤ T i :=
    (Nat.cast_le.mpr (v i).1.2).trans (soap_small.trans (small i))
  have a := Paid.input (F:=F) (a:=X) (T:=T)
  have p : Paid F X ps T := a.snd.snd.fst
  have n : Paid F X ns T := a.snd.fst
  have st : Paid F X is₀ T := a.snd.snd.snd.fst
  have t : Paid F X Ts T := a.snd.snd.snd.snd.fst
  have o : Paid F X os T := a.snd.snd.snd.snd.snd.fst
  have j : Paid F X js T := a.snd.snd.snd.snd.snd.snd.fst
  have x : Paid F X xs T := a.snd.snd.snd.snd.snd.snd.snd
  have keys : Paid F X (fun i => (hs₀ i).key) T := a.fst
  have read := paid_inspect b p sz t o j x.snd.snd.fst
  have e := pay_eligible b p sz o j x.snd.snd.fst
  have u : Paid F X (fun i => decide (hot i)) T :=
    (t.pair e).thenFixed (show Fixed F (fun j : ℕ × ℕ => decide (j.1 < j.2)) by circuit) b
  refine (Paced.choose (b:=fun i => runIf ex solver (hs₀ i) (ns i) (ps i) (is₀ i) (xs i)
      (inspect (ps i) (Ts i) (os i) (js i) (xs i).2.2.1)) (d:=xs) b (u.paced Q) ?_
      ((x.paced Q).pull Subtype.val)).congr (fun i => ?_)
  · let l : {i // decide (hot i) = true} → ι := Subtype.val
    have good (i : {i // decide (hot i) = true}) : hot (l i) := of_decide_eq_true i.property
    exact priced_run dt hg (fun i => (v (l i)).2 (good i))
      (fun i => le_of_eq (ite_eq_left (good i)).symm)
      (keys.pull l) (n.pull l) (p.pull l) (st.pull l) (x.pull l) (read.pull l)
  simp only [apply,hot,decide_eq_true_eq]

end NR15.Root.Solo.Restore

