import NR15.Tier.StScale

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r h n m l o j d W : ℕ}
  {T : Selection r}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}


open Branched.Rescan.Period
variable {z' : Cabinet F}


variable {K' : Matrix (Fin n) (Fin n) F}

variable {b' : ℕ} {book : Layout b' T n} {τ : Account n}

variable {w : Review.Data F}

variable {ν : Fin n → Prop} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

open Branched.Reduce Branched.Reduce.Peel Branched.Restitch Phys.Bands
variable {I : Type} [Fintype I] {ν₀ : Reprice.Task I n}

open Phys.Reader.Collect.Splitter Postorder.Split.Pages Postorder.Split.Pages.Compressed
variable {L₀ : Roll.Layer F} {U : ℝ}

variable {y₀ : ι → Roll.Layer F} {x₀ : ι → Tableau F}
  {N₀ H₀ D₂ : ι → ℕ} [∀ i, NeZero (n₀ i)]

variable {N H : ℕ}


namespace Accept
variable (v : Accept n L₀ x)
include v

theorem count : (Collect.extract L₀).1 ≤ 10*n :=
  v.compact.width (e:=Function.Embedding.refl (Fin n)) (c:=0) (l:=(Collect.extract L₀).1)
    (Nat.zero_add _).le (fun _ _ _ i _ => ⟨i,rfl⟩) (NeZero.pos _)

theorem events (w : (rowSet n x.1.2.1).card = d) :
    eventCount L₀ ≤ n*(2*d+2) + 2*(10*n) := by
  obtain ⟨L,u,s,p,_⟩ := v.compact.compact
  have a := Collect.Traffic.total_events (lit:=x.1.2.1) v.good ⟨L,u,s,p⟩
  have l : (Collect.Rapid.extract L₀).1 ≤ (Collect.extract L₀).1 := by
    rw [v.good.count]
    exact (v.good.cost (Roll.depth L₀+1) (Collect.start L₀)).1.trans
      ((zero_add _).le.trans (min_le_left _ _))
  rw [w] at a
  rw [eventCount,v.good.size]
  exact a.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (l.trans v.count)) _)

theorem price (w : (rowSet n x.1.2.1).card = d) :
    readerFee L₀ ≤ Restart.openingLimit n d (10*n) (Roll.depth L₀) := by
  refine le_trans (b:=Restart.readLimit n d (10*n) (Roll.depth L₀)) ?_
    ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by
      unfold Reduce.line;positivity)))
  have t := v.events w
  simp only [readerFee,Restart.readLimit,Collect.Splitter.rate,firstView,v.good.size]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (by omega))

theorem allocate (w : (rowSet n x.1.2.1).card = d)
    (b : Stature n (colors n x.1.2.1) h 0 (Collect.extract L₀))
    (c : 4*h+5 ≤ H) (y : 8*d+5 ≤ H*H)
    (l : H*H ≤ N) (j : 10*n+1 ≤ N) (k : n+8*d+5 ≤ N)
    (q : logFactor (Roll.depth L₀) ≤ 8 * logFactor N) :
    Allocate N H (4*h+5+0) n L₀ x (Bar.charge N H 0) := by
  have o := Bar.charged N H 0
  have a : (operand n L₀ x).2.width = n := rfl
  have r : (rowSet (operand n L₀ x).2.width (operand n L₀ x).1).card = d := w
  have t := v.count
  refine ⟨by exact_mod_cast (show 1 ≤ Bar.charge N H 0 by omega),
    by exact_mod_cast (show n ≤ Bar.charge N H 0 by omega),?_,Bar.costs _ _ _,?_,?_⟩
  · refine (v.price w).trans (Bar.opening (by omega) y ?_ q)
    have m : 10*n ≤ 165*(0+1)*N := by omega
    exact m.trans (Nat.le_mul_of_pos_right _ (logFactor_pos _))
  · refine ⟨Pages.LocalPath.shallow (Canvas.open_input v.valid) (Stature.bounded b),?_,?_,c,l,
      t.trans (by omega),q⟩
    · rw [r];unfold Canvas.slots Canvas.runs;omega
    rw [r,a];unfold Canvas.runs;omega
  have g := v.valid.result.2
  change _ ≤ 4*(rowSet n x.1.2.1).card+2 at g
  rw [w] at g
  exact le_trans (Restart.translate_mono (n:=n) le_rfl t (by
    exact g.trans (by omega : 4*d+2 ≤ 6*d+2))) (Bar.stripe j y)

end Accept

end NR53.Repair.Actual.Middle.Veil
