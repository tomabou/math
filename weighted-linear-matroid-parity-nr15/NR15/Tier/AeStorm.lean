import NR15.Tier.AdStorm
import NR15.Root.MdGuided
import NR15.Flag.GlassBasis
import NR15.Flag.RailGrant
import NR15.Flag.RailRestore
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b k o l d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

open Phys.Bands

variable {T : ℕ} {δ r₀ : Fin n → ℕ}

open Spin.Deferred.Nested
variable {J K : Matrix (Fin n) (Fin n) F} {M : (Fin n → F) →ₗ[F] (Fin n → F)}
  {root : Fin n → Fin n}

open Branched.Reduce Branched.Reduce.Peel Branched.Rescan NR53.Repair.Actual.Forest

open NR53.Repair.Actual.Middle.Veil.Release
variable {m : Menu n} {τ : Account n} {φ g : Fin n → Fin n}
  {X₀ H₀ L : Set (Fin n)} {Y : Set (Fin n)} {side : Fin n → Bool}

variable {ν : Fin n → Prop} {χ' : Fin n → Bool}

variable {x : Tableau F}

open NR15.Cedar
variable {P' : FamilyOut F (Fin n)} {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' : Fin n → ℤ} {I : Set ℕ}

open NR15.Radius NR53.Branched.Refill NR53.Branched.Rescan.Renew
open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
variable {h W r₁ p₁ : ℕ} {Λ : Selection r₁} {a₀ : Layout p₁ Λ n} {V : Grid F}
  {C D : Matrix (Fin n) (Fin n) F} {labels mates : Mem ℕ} {inc : Mem ℤ}
  {b₀ : Review.Data F}


open Prefixes
variable {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {β : Spin.Structure (Fin n)} {G D₀ D₁ : Matrix (Fin n) (Fin n) F}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {O : Form F (Fin n → F)}
  {out : Raise.Done F} {file : Refill.File F} {z' : Cabinet F}

open NR15.Filtered
namespace Pinnacle

open Spin.Deferred.Nested.Cut
variable {N H R R' t₀ b₁ P₀ : ℕ} {η : Replace.Packet F} {G₀ : Fin n → FamilyOut F (Fin n)}
    {pin : Fin n → Fin n}


open NR15.Root.Mid Branched.Restart Period.Bound
variable {x₁ : Pencil F} {y₁ : Atlas F} {S₀ S : Selection r₁} {s : S ⊆ S₀}
    {task : Reprice.Task (Ordinary.Name p₁ S₀) n} {c ξ ζ : Upper (Fin n)}
    {Q P₁ P₂ : FamilyOut F (Fin n)}
    {E E₁ E₂ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
    {A O₁ : Wedge.Form F (Fin n → F)} {σ : Fin n → ℤ}
    {z₀ : Shelf F} {U V₀ W₀ : Grid F} {D' : Postorder.Split.Table} {p₀ : Mem ℕ}
    {a : Mem ℕ} {h₁ : Mem F} {u₁ : Addr} {symbols : Mem Bool}

open Lobby Glass
variable {j₁ : Fin n → Fin n}

open Intake
variable {buf : Buffer F} {M' : (Fin n → F) →ₗ[F] (Fin n → F)}

variable {p₂ : ℕ} {a₁ : Layout p₂ (∅ : Selection 0) n} {U₂ : Grid F}
    {q₁ : Fin n → ℤ}

open NR15.Reel NR15.Shoal NR15.Log Transit
open Postorder Postorder.Split

variable {m₁ : Mem Bool} {Q₁ Q₂ : ℕ} {strip : Splice.Strip F} {V₁ V₂ : Matrix (Fin n) (Fin n) F}

namespace Express
structure Runnable (n d N H b W k Q₁ Q₂ : ℕ) [NeZero n] (solver : Sparse.Input F → Sparse.Stage F)
    (w : Review.Data F) : Prop where
  repair : LocalBudget w n d W b k
  width : w.file.rows = d
  panels : Budgeted n d (2*N) (jobOut solver w) (panelTime (2*N) H) (logFactor (2*N))
  former : Available n d N (6*H) (6*b) Q₁ w (previous w)

  later : FreshReady n d N H b Q₂ w (Review.hot_output solver w).1 w.heads
  depth : w.cap = b
  shots : Review.Shots (6*b*n) (Review.woven (recorded n w) solver w)
  ledger : Review.Sizes (W*(74*k)) (b*(74*k)) (Review.archiveAll solver w)

namespace JoinedAt
variable (s₁ : JoinedAt n d b W solver w c τ φ z μ X C M G D a₀ α β P A₀ E B p q O M')
include s₁

theorem runnable (m : Rail.Scale n d P₀ N H R b₁ t₀ T) (bp : 0 < b) (bh : b ≤ H)
    (a : Affordable n H b Q₁ w w.file.tape α) (t : w.file.tape.2.1.1 = n)
    (a' : FreshReady n d N H b Q₂ w (Review.hot_output solver w).1 w.heads)
    (iss : Uncut.Issuer F) (h : HotSolves solver)
    (x : Shallow N H b (rowBits n d) X z) (w₀ : N*b ≤ W*(H*H))
    (w₁ : b*W ≤ 2*N) (k₀ : w.changed.card ≤ k) :
    Runnable n d N H b W k Q₁ Q₂ solver w := by
  obtain ⟨_,_,e⟩ := s₁.service.breakdown s₁.intro.supply s₁.canonical iss h
  have v := e.size
  rw [s₁.cap] at v
  have t₁ := Nat.mul_le_mul_left W (Nat.mul_le_mul_left 74 k₀)
  have t₂ := Nat.mul_le_mul_left b (Nat.mul_le_mul_left 74 k₀)
  exact ⟨s₁.localPrice k₀,s₁.width,s₁.patched_budget m x w₀ w₁,s₁.former m bp bh a t,a',s₁.cap,
    (s₁.probe t iss h).sizes,v.old.trans t₁,v.oldRows.trans t₂,
    v.new.trans t₁,v.newRows.trans t₂⟩

end JoinedAt
universe u₀

def restored (ex : NR15.Exception.Solver.{u₀} F) (w : Review.Data F)
    (n d b : ℕ) (strip : Splice.Strip F) (V : Grid F) :=
  ex.run n d b strip.1 strip.2.1 strip.2.2 (signals n w) (signals n w) w.heads V

def refresh (ex : NR15.Exception.Solver.{u₀} F) (solver : Sparse.Input F → Sparse.Stage F)
    (w : Review.Data F) (n d H : ℕ) (V : Grid F) :=
  restored ex w n d w.cap (Review.hot_output solver w).1 (revisited solver w n d (6*H) V)

theorem applyFresh (ex : NR15.Exception.Solver.{u₀} F)
    (a : FreshReady n d N H b Q₁ w strip w.heads) (e : w.cap = b)
    (t : Reads d V K) :
    Reads d (restored ex w n d w.cap strip V)
      (transport (Spur.drive false (Shoal.charged strip.1 (revised w n))) K) := by
  have l : NR15.Root.Match.Lined (rowBits n d) K V := fun i j h => t i j (of_decide_eq_true h)
  rw [e]
  exact fun i j h => ex.moved a l i j (decide_eq_true h)

namespace JoinedAt
variable (s₁ : JoinedAt n d b W solver w c τ φ z μ X C M G D a₀ α β P A₀ E B p q O M')
include s₁
variable (ex : NR15.Exception.Solver.{u₀} F)
include ex

theorem applied (a : Available n d N (6*H) (6*b) Q₁ w (previous w))
    (a' : FreshReady n d N H b Q₂ w (Review.hot_output solver w).1 w.heads)
    (iss : Uncut.Issuer F) (h : HotSolves solver)
    (t : Reads d V C) : Reads d (refresh ex solver w n d H V) (transport D C) := by
  obtain ⟨V₁,V₂,e⟩ := s₁.service.breakdown s₁.intro.supply s₁.canonical iss h
  have u := e.live s₁.intro.supply s₁.service
  rw [s₁.width] at u
  have v := u.apply (duplexed (swing a true t))
  have y := applyFresh ex a' s₁.cap (fun i j g => v.fst i j g j.isLt)
  rw [transport_comp,transport_comp] at y
  rw [e.act]
  exact y

theorem rect (a : Available n d N (6*H) (6*b) Q₁ w (previous w))
    (a' : FreshReady n d N H b Q₂ w (Review.hot_output solver w).1 w.heads)
    (iss : Uncut.Issuer F) (h : HotSolves solver)
    (t : Rect z V C) (e : z' = replant solver w n z μ labels R U) :
    Rect z' (refresh ex solver w n d H V) (transport D C) := by
  have wd : (Repair.printed z).1.2 = d := by rw [s₁.posting.bounds,s₁.width]
  have wd' : (Repair.printed z').1.2 = d := by rw [e];exact wd
  have y : shade n z' = shade n z := by rw [e];rfl
  refine ⟨transport_alt _ t.1,?_,?_⟩
  · rw [y]
    apply s₁.positioned.link.shade.cross
    intro i j h
    rw [t.2.1 i j h]
    simp
  rw [wd']
  exact applied s₁ ex a a' iss h (wd ▸ t.2.2)


end JoinedAt

theorem price_growth {δ : ℝ} (g : 0 ≤ δ) :
    Hull.price δ N H Q₁ ≤ Hull.price δ N (6*H) Q₁ := by
  have h : H ≤ 6*H := by omega
  have m := Nat.mul_le_mul h h
  unfold Hull.price Spur.price Spur.adjust
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr m) g) _ (by positivity) (by positivity)
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.add_le_add m (Nat.mul_le_mul_right _ h))))

end Express
end Pinnacle
end NR53.Repair.Actual.Middle.Veil

