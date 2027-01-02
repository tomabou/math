import NR15.Flag.ActiveRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l d : ℕ}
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


def read_grid (n d : ℕ) (V : Grid F) := rectangle d n (fun i j => if j < d then 0 else V i j)

set_option maxHeartbeats 770000 in
theorem active_rows
    (u : Received task s c τ d N H b₁ t₀ T κ z W₀ K J)
    (r : Arrival z T (initial n z K) τ.root J x₁ V C M)
    (w : Slice.Inside κ (fun k => ¬Slice.heavy n κ (Retie.lit n d) (Slice.sort N H H) k)
      J (rowBits n d) U)
    (grade : Graded J (rowBits n d) Bool.not) (low : b ≤ H)
    (scope : ∀ i, π i ≠ τ.base i → cluster x₁.cabinet i ⊆ c.zone)
    (away : ∀ i, π i ≠ τ.base i → Disjoint (cluster x₁.cabinet i) c.hidden)
    (light : ∀ i, π i ≠ τ.base i →
      mass (Slice.sort N H b) (rowBits n d) (cluster x₁.cabinet i) ≤ N*b) :
    ActiveCells n d N H b c x₁.cabinet π τ.base J (read_grid n d U) := by
  refine ⟨scope,away,light,?_⟩
  intro i p j j₀ k k₀ h
  have t : rowBits n d j = true := decide_eq_true h
  rw [read_grid,rectangle_in _ h k.isLt]
  by_cases q : k.val < d
  · rw [ite_eq_left q]
    symm
    apply not_ne_iff.mp
    intro a
    have y₀ := grade j k a
    rw [t,show rowBits n d k = true from decide_eq_true q] at y₀
    cases y₀
  rw [ite_eq_right q]
  by_cases h₀ : depthOf x₁.cabinet j = 0
  · have e := Reading.same (u:=u) (r:=r) (i:=j) (j:=k)
      ((show currentPin n x₁.cabinet j = _ from j₀).trans (Eq.symm k₀))
      h₀ (scope i p j₀) (Set.disjoint_left.mp (away i p) j₀)
    exact (q (of_decide_eq_true (e.trans t))).elim
  obtain ⟨o,ho,y⟩ := Reading.marked (u:=u) (r:=r) (Nat.pos_of_ne_zero h₀)
  have eq : cluster x₁.cabinet i = Old.area n κ o := by
    rw [← y,cluster,cluster,show currentPin n x₁.cabinet j = _ from j₀]
  apply w _ _ t
  refine ⟨o,ho,?_,eq ▸ j₀,eq ▸ k₀⟩
  intro x
  have s : N*H < mass (Slice.sort N H H) (Bands.colors n (Retie.lit n d))
      (Old.area n κ o) := x.1
  rw [Retie.lit_bits,← eq] at s
  exact s.not_ge ((light i p).trans (Nat.mul_le_mul_left N low))

open NR15.Run

theorem paid_read_grid {ι : Type*} (n₀ d₀ : ι → ℕ) (x : ι → Grid F) :
    Paid F (fun i => (n₀ i,d₀ i,x i)) (fun i => read_grid (n₀ i) (d₀ i) (x i))
      (fun i => ((d₀ i:ℝ)+1)*((n₀ i:ℝ)+1)) := by
  let Y := ℕ × ℕ × Grid F
  refine Fixed.payRect (show Fixed F (fun a : Y => a.2.1) by circuit)
    (show Fixed F (fun a : Y => a.1) by circuit)
    (show Fixed F (fun a : (Y × ℕ) × ℕ =>
      if a.2 < a.1.1.2.1 then 0 else a.1.1.2.2 a.1.2 a.2) by circuit) _ ?_ ?_
  · intro i
    exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  intro i
  dsimp
  refine ⟨?_,?_,?_⟩ <;> nlinarith [Nat.cast_nonneg (α:=ℝ) (d₀ i),
    Nat.cast_nonneg (α:=ℝ) (n₀ i)]


end Pinnacle
end NR53.Repair.Actual.Middle.Veil

