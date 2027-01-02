import NR15.Tier.BvStorm
import NR15.Flag.RatesQuota
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Solo.Relaunch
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
variable {F₁ F₂ : Matrix (Fin n) (Fin n) F} {ζ ξ₀ : Upper (Fin n)} {π' : Fin n → ℤ}
    {P₁ P₂ : FamilyOut F (Fin n)} {A₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {x : Front.Cabinet F} {U : Grid F} {v₀ : Fin n → Fin n → Prop}

open NR53.Phys.Reader NR53.Front.Look
open NR53.Wedge.Spin.Deferred.Mixed NR53.Wedge.Spin.Fold
variable {flags : Mem Bool} {names : Mem ℕ} {f : Fin n → Fin n} {P₀ : FamilyOut F (Fin n)}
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

open Prefixes
variable {J₂ : Selection p}

open NR53.Branched.Rescan.Renew
variable {w₁ : Fin p → ℤ} {o₀ o₁ : Mem Bool}

variable {solver : Sparse.Input F → Sparse.Stage F} {t₁ b₁ L₁ k₁ : ℕ}
  {ν : Fin n → Prop}
open NR15.Flag.StaticCost



abbrev Packet (F : Type) := (Pivot.Scroller F × ℕ × ℕ × ℕ × ℕ × ℕ) ×
  ((ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ) × (Addr × Mem F × Mem ℕ) × Mem Bool × Mem Bool

def supply (n d p N H a b M R t₁ b₁ : ℕ) (x : Pivot.Scroller F)
    (u : Addr) (h : Mem F) (a₂ : Mem ℕ) (z y : Mem Bool) : Packet F :=
  ((x,N,H,a,b,M),((n,d,p),R,t₁,b₁),(u,h,a₂),z,y)

def bill (δ₀ : ℝ) (N H M R b k L : ℕ) :=
  max (Pivot.budget δ₀ N H M) (Express.tax δ₀ N H R b k (quot H b L) (quot H b k))

theorem Ready.grid (ex : NR15.Exception.Solver.{ug} F)
    (u : Ready ex solver δ₀ n d p N H a b₀ M₀ R t t₁ b₁ k₁ L₁ g u₂ h₂ a₂ o₀ o₁) :
    (d+1:ℝ)*(n+1:ℝ) ≤ bill δ₀ N H M₀ R b₁ k₁ L₁ := by
  rw [mul_comm]
  exact le_trans u.travel.2.fuel.visit.board (le_max_right _ _)

theorem Ready.count (ex : NR15.Exception.Solver.{ug} F)
    (u : Ready ex solver δ₀ n d p N H a b₀ M₀ R t t₁ b₁ k₁ L₁ g u₂ h₂ a₂ o₀ o₁) :
    (p:ℝ) ≤ bill δ₀ N H M₀ R b₁ k₁ L₁ := by
  have e : (p:ℝ) ≤ n := Nat.cast_le.mpr u.travel.2.scale.names
  linarith only [e,u.grid ex,Nat.cast_nonneg (α:=ℝ) d,mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg n)]

variable (ex : NR15.Exception.Solver.{ug} F)
  {ns ds ps Ns Hs as₀ bs Ms Rs ts times levels ks Ls : ι → ℕ}
  [∀ i, NeZero (ns i)] {xs : ι → Pivot.Scroller F}
  {us : ι → Addr} {hs : ι → Mem F} {az : ι → Mem ℕ}
  {os ys : ι → Mem Bool}
  (grants : ∀ i, Ready ex solver δ₀ (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i)
    (Rs i) (ts i) (times i) (levels i) (ks i) (Ls i) (xs i) (us i) (hs i) (az i) (os i) (ys i))

include grants

local notation "request₀" => fun i => supply (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i)
    (Rs i) (times i) (levels i) (xs i) (us i) (hs i) (az i) (os i) (ys i)
local notation "charge₀" => fun i => bill δ₀ (Ns i) (Hs i) (Ms i) (Rs i) (levels i) (ks i) (Ls i)
local notation "group₀" => fun i => account (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i)
    (Ms i) (xs i) (us i) (os i) (ys i)

theorem fee_book : Budget (charge₀) := by
  intro i
  apply le_trans _ ((grants i).grid ex)
  exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)

set_option maxHeartbeats 1800000 in
theorem prepared (e : 0 < δ₀) :
    Paid F (request₀) (fun i => Pinnacle.launch (ns i) (ds i) (Hs i) (Rs i)
      (times i) (levels i) (xs i).1
      (Pivot.view (xs i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i))
      (full (xs i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i))
      (xs i).2.1 (xs i).2.2 (us i) (hs i) (az i) ((group₀) i)) (charge₀) := by
  let X := request₀
  let B := charge₀
  have b : Budget B := fee_book ex grants
  have m (i) : Pivot.budget δ₀ (Ns i) (Hs i) (Ms i) ≤ B i := le_max_left _ _
  have r := Paid.input (F:=F) (a:=X) (T:=B)
  have f := r.fst.seq (paid_views e (fun i => (grants i).filed) m)
  have l := r.fst.seq (paid_full e (fun i => (grants i).filed) m)
  let a := fun i => bumped (us i) (os i) (ys i) (xs i).1.fee
  have s : Fixed F (fun x : Packet F => (bumped x.2.2.1.1 x.2.2.2.1 x.2.2.2.2 x.1.1.1.fee,
    x.2.1.1.2.2)) := by circuit
  have h := (s.paid X b).seq (Raise.paid_fill a ps b (fun i => (grants i).count ex))
  have j := (r.snd.fst.fst.fst.pair (r.snd.fst.fst.snd.fst.pair f.fst)).seq
    ((paid_read_grid ns ds (fun i => small (xs i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i))).mono
      (fun i => (grants i).grid ex))
  have w : Paid F X (group₀) B :=
    ((r.fst.fst.fst.fst.fst.snd.pair h.snd.snd).pair
      (r.fst.fst.fst.snd.fst.pair h.snd.fst)).pair j
  let Y := Packet F × Grid F × Grid F
  have q : Fixed F (fun x : Y => Rail.pack x.1.2.1.1.1 x.1.2.1.1.2.1 x.1.1.2.2.1 x.1.2.1.2.1
    x.1.1.1.1 x.2.1 x.2.2 x.1.1.1.2.1 x.1.1.1.2.2 x.1.2.2.1.1 x.1.2.2.1.2.1 x.1.2.2.1.2.2) := by circuit
  exact ((r.pair (f.snd.pair l)).thenFixed q b).pair
    (r.snd.fst.snd.snd.fst.pair (r.snd.fst.snd.snd.snd.pair w))

set_option maxHeartbeats 1800000 in
theorem paced_settle (hg : HotSolves solver) (e : 0 < δ₀) :
    Paced F (request₀) (fun i => settle ex solver (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i)
      (bs i) (Ms i) (Rs i) (times i) (levels i) (xs i) (us i) (hs i) (az i) (os i) (ys i))
      (charge₀) (fun i => logFactor (36*Ns i)) := by
  let B := charge₀
  let q := fun i => logFactor (36*Ns i)
  have r := Paced.input (F:=F) (a:=request₀) (T:=B) (Q:=q)
  have l := (prepared ex grants e).paced q
  have p := Express.pay_result ex (fun i => (grants i).travel.1) (fun i => (grants i).travel.2) hg e
  have a := l.seq (p.mono (fun i => le_max_right _ _))
  exact (a.fst.pair r.fst.snd).thenPaid
    (paid_rejoin e (fun i => (grants i).final) (fun i => le_max_left _ _))

end NR15.Root.Solo.Relaunch
