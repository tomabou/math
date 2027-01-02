import NR15.Tier.XcPush
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Old
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable [NeZero n] {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}

variable {α γ : Spin.Structure (Fin n)} {T' : FamilyOut F (Fin n)}
  {B₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {π' p' σ' : Fin n → ℤ} {chk : Check F (Fin n)} {Y₀ : Set (Fin n)}
  {F₀ : Form F (Fin n → F)} {G : Matrix (Fin n) (Fin n) F}


variable {Y' : Type} {u' : Route F n Y'} {h l₀ l₁ : ℤ} {m₀ m₁ d₁ t : ℕ}
variable {μ : Fin n → Prop}

open NR15.Watch NR53.Branched.Rescan.Period
variable {v₁ : Route F n Y'} {w : ℤ} {j₁ : Fin n}

local notation "R" => route root y H₀
local notation "P" => Refill.File.pile y n
variable {l' : ℕ}


theorem Tick.unique {z : Pile F} (v : Tick z k h) (t : Tick z l' h) :
    k = l' := by
  have eq (a b : ℕ) (p : a < b) (w : Tick z a h) (y : Tick z b h) : False := by
    have u := y.range
    have s := w.hi
    rw [Watch.roof,ite_eq_right (show a ≠ z.2.1 by omega)] at s
    have g : Watch.bottom z (a+1) ≤ Watch.bottom z b :=
      sum_le_sum_of_subset (range_mono p)
    have := y.lo
    omega
  exact le_antisymm (le_of_not_gt fun r => eq _ _ r t v)
    (le_of_not_gt fun r => eq _ _ r v t)

theorem stage (x : i ∈ area n y.tape o) (e : o < m) :
    let k := level y (o+1) i
    Watch.bottom (P m i) k = Repair.length (P o i) ∧
      Watch.roof (P m i) k = Repair.length (P (o+1) i) ∧
      ((P m i).2.2 (k-1)).2.2.1 = charge y o i := by
  let k := level y (o+1) i
  have v : 0 < k := by rw [show k = _ from level_add x];omega
  induction m with
  | zero => omega
  | succ m ih =>
    dsimp only
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ e) with rfl|b
    · have z : Drift (y.flags o).2.2.2.1.toNat (P o i) (P (o+1) i) := by
        rw [(added x).1]
        exact .push _ _ _ _
      have t := next_eq z (le_refl _) (show (P o i).2.1 < (P (o+1) i).2.1 by
        rw [(added x).1];exact Nat.lt_succ_self _)
      rw [Watch.roof,ite_eq_left rfl] at t
      refine ⟨by rw [level_add x];exact t.symm,?_,?_⟩
      · exact ite_eq_left rfl
      rw [level_add x,Nat.add_sub_cancel,(added x).1,level]
      simp only [Pile.add,store,ite_true]
    obtain ⟨s,t,d⟩ := ih b
    by_cases f : i ∈ area n y.tape m
    · have z : Drift (y.flags m).2.2.2.1.toNat (P m i) (P (m+1) i) := by
        rw [(added f).1]
        exact .push _ _ _ _
      have g : k ≤ (P m i).2.1 := level_mono y i b
      have q : k < (P (m+1) i).2.1 := by
        rw [(added f).1]
        exact Nat.lt_succ_of_le g
      have l : Watch.Save (P m i) (P (m+1) i) k :=
        ⟨q.le,fun j e => by unfold core;rw [z.saved g _ e]⟩
      change Watch.bottom _ k = _ ∧ Watch.roof _ k = _ ∧ ((P (m+1) i).2.2 (k-1)).2.2.1 = _
      rw [← l.level,Watch.roof,ite_eq_right q.ne,← next_eq z g q,← z.saved g _ (by omega)]
      exact ⟨s,t,d⟩
    rw [idle f]
    exact ⟨s,t,d⟩

theorem occurrence (x : Age (R) i o h) (e : o < m) :
    Tick (P m i) (level y (o+1) i) h := by
  have z : i ∈ area n y.tape o := x.live
  have a := stage z e
  refine ⟨by rw [level_add z];omega,level_mono y i e,?_,?_⟩
  · rw [a.1,tall_size (root:=root) (H₀:=H₀)]
    exact x.start
  rw [a.2.1,tall_size (root:=root) (H₀:=H₀)]
  exact x.stop

end NR15.Radius
