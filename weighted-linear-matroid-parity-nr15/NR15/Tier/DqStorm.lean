import NR15.Tier.DpStorm
import NR15.Flag.RatesEnvelope
import NR53.FlipLast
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


open NR15.Root.Cargo

variable {ℓ mass₀ T₁ : ℕ} {side₀ : NR15.Flag.Macro.Migrate.EntryData F}

variable {W' : Pivot.Scroller F} {T₂ T₃ : ℕ} {gate : Set (Fin n) → Prop}

variable {g₀ : Cargo.Part F n} {κ κ₁ κ₂ : Replace.Packet F}
  {c₀ c₁ c₂ : Upper (Fin n)} {skip₀ : Set (Fin n) → Prop}

variable {ns ds ps Ns Hs as₀ bs Ms Rs ts times levels ks Ls : ι → ℕ}
  {xs : ι → Pivot.Scroller F} {us : ι → Addr} {hs : ι → Mem F} {az : ι → Mem ℕ}
  {os ys : ι → Mem Bool} {sides : ι → NR15.Flag.Macro.Migrate.EntryData F}


theorem filed_rejoin (v : Pivot.Filed g N H a b₀ M₀) :
    Pivot.Filed (rejoin g N H a b₀ M₀) N H a b₀ M₀ := v

theorem soap_bound (s : StaticCost.Shape N H M₀) (e : 0 < δ₀) :
    soap N H ≤ envelope δ₀ N H M₀ b₀ k := by
  apply le_trans _ (s.envelope_base e)
  apply StaticCost.allot (C:=4) _ (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (le_trans StaticCost.main (StaticCost.expand e)) (by norm_num))
  have x : (1:ℝ) ≤ H := by exact_mod_cast s.large
  have z := one_le_mul_of_one_le_of_one_le x x
  have y : (1:ℝ) ≤ N := by
    exact_mod_cast (Nat.le_trans (one_le_mul_of_one_le_of_one_le s.large s.large) s.room)
  have h : (1:ℝ) ≤ M₀ := by exact_mod_cast s.radius
  apply le_trans (b:=(2*(N:ℝ))*(2*((H:ℝ)*H)))
  · unfold soap
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  rw [show (2*(N:ℝ))*(2*((H:ℝ)*H)) = 4*((N:ℝ)*H^2) by ring]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) h) (by norm_num)

section
variable (ex : NR15.Exception.Solver.{ug} F) [∀ i, NeZero (ns i)]
  (grants : ∀ i, Ready ex solver δ₀ (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i)
    (Rs i) (ts i) (times i) (levels i) (ks i) (Ls i) (xs i) (us i) (hs i) (az i) (os i) (ys i))

include grants

local notation "request₀" => fun i => supply (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i)
    (Rs i) (times i) (levels i) (xs i) (us i) (hs i) (az i) (os i) (ys i)
local notation "charge₀" => fun i => bill δ₀ (Ns i) (Hs i) (Ms i) (Rs i) (levels i) (ks i) (Ls i)
local notation "shifted₀" => fun i => settle ex solver (ns i) (ds i) (ps i) (Ns i) (Hs i) (as₀ i)
      (bs i) (Ms i) (Rs i) (times i) (levels i) (xs i) (us i) (hs i) (az i) (os i) (ys i)

set_option maxHeartbeats 150000 in
theorem paced_clean (hg : HotSolves solver) (e : 0 < δ₀)
    (w : ∀ i, ns i ≤ Ns i)
    (h : ∀ i, soap (Ns i) (Hs i) ≤ T i) (j : ∀ i, (charge₀) i ≤ T i) :
    Paced F (request₀) (fun i => rinse (ns i) (ps i) (us i) ((shifted₀) i))
      T (fun i => logFactor (36*Ns i)) := by
  have f (i) : Pivot.Filed ((shifted₀) i) (Ns i) (Hs i) (as₀ i) (bs i) (Ms i) := filed_rejoin (grants i).final
  have u (i) : ps i ≤ Ns i := (grants i).travel.2.scale.names.trans (w i)
  have r := Paced.input (F:=F) (a:=request₀) (T:=T) (Q:=fun i => logFactor (36*Ns i))
  have l := r.snd.fst.fst
  have v := (paced_settle ex grants hg e).mono j
  exact (v.pair (l.fst.pair (l.snd.snd.pair r.snd.snd.fst.fst))).thenPaid
    (paid_rinse f w u h us)
end

end NR15.Root.Solo.Relaunch

