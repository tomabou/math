import NR15.Tier.VbMount
import NR15.Flag.Refit
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Phys Wedge Wedge.Spin
open Phys.Reader Phys.Reader.Collect Spin.Deferred Branched Branched.Rescan.Period
open NR15 NR15.Root NR15.Watch NR15.Flag
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} [NeZero n]
  {κ κ' : Replace.Packet F} {i j t : Fin n} {b e k o l r d : ℕ}
  {z y : Cabinet F} {χ : Fin n → Bool} {p q π : Fin n → ℤ}
  {α : Spin.Structure (Fin n)} {γ : Upper (Fin n)}
  {P : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {f : Fin n → Fin n} {X : Set (Fin n)} {μ : Mem Bool}

namespace Prefixes
open Branched.Reduce Branched.Reduce.Peel NR53.Repair.Actual.Middle.Veil.Release
variable {χ₁ : Fin n → Bool} {T : ℕ} {ν : Fin n → Prop} {d₀ : Fin n → ℕ}


variable {h g : Pile F}

theorem gap (a : TrueDepth h) (x : 0 < k) (u : k ≤ l) (v : l ≤ h.2.1) :
    Watch.bottom h k + (l-k) ≤ Watch.bottom h l := by
  induction l, u using Nat.le_induction with
  | base => simp
  | succ o u ih =>
    have e := a.below o v
    have := ih (by omega)
    unfold Watch.bottom;rw [sum_range_succ]
    unfold Watch.bottom at this
    omega

theorem room (a : TrueDepth h) (x : 0 < k) (u : k ≤ h.2.1) :
    Watch.bottom h k + (h.2.1-k) < Repair.length h := by
  have := gap a x u le_rfl
  have e := a.head
  change _ < h.1 + Watch.bottom h h.2.1
  omega

theorem enough (a : TrueDepth h) : h.2.1 ≤ Repair.length h := by
  by_cases u : 1 ≤ h.2.1
  · have := room a (k:=1) (by decide) u
    omega
  omega

theorem tick_at (a : TrueDepth h) (x : 0 < k) (u : k ≤ h.2.1) :
    Watch.Tick h k (Watch.bottom h k) := by
  refine ⟨x,u,le_rfl,?_⟩
  rw [Watch.roof]
  split
  · have := room a x u
    omega
  have := gap a x (show k ≤ k+1 by omega) (by omega)
  omega

theorem some_tick (a : TrueDepth h) (w : k < Repair.length h) :
    ∃ l, Watch.Tick h l k := by
  have y : 0 < h.2.1 := by
    by_contra! p
    have p := Nat.eq_zero_of_le_zero p
    simp [Repair.length,p,a.head.mpr p] at w
  have u : ∃ l, 0 < l ∧ l ≤ h.2.1 ∧ k < Watch.roof h l :=
    ⟨_,y,le_rfl,by simpa [Watch.roof] using w⟩
  obtain ⟨c,b,v⟩ := Nat.find_spec u
  refine ⟨_,c,b,?_,by exact_mod_cast v⟩
  generalize e : Nat.find u = o at *
  by_cases f : o = 1
  · rw [f]
    simp [Watch.bottom,(a.below 0 y).mpr rfl]
  by_contra! s
  have d := Nat.find_min u (m:=o-1) (by omega)
  apply d
  refine ⟨by omega,by omega,?_⟩
  rw [Watch.roof,ite_eq_right (show o-1 ≠ h.2.1 by omega),Nat.sub_add_cancel c]
  omega

theorem tail_mass (a : TrueDepth h) (y : Watch.Tick h k l) :
    h.2.1 + l ≤ Repair.length h + k := by
  have f := y.hi
  have g := y.range
  rw [Watch.roof] at f
  split at f
  · omega
  have u := room a (show 0 < k+1 by omega) (by omega)
  omega

def Pass (n T : ℕ) (z y : Cabinet F) := ∀ i : Fin n, ∃ t : ℤ, t ≤ T ∧
  Watch.Paths n z y i t ∧ Reserved i z y t

def limit (z : Cabinet F) (T : ℕ) (i : Fin n) := depthOf z i - (2*T+3)

theorem Pass.depth (v : Pass n T z y) (a : TrueDepth (piles n z i))
    (b : TrueDepth (piles n y i)) : depthOf y i ≤ limit z T i + (5*T+4) := by
  obtain ⟨t,y₀,r,_,u,_⟩ := v i
  have d := r.cost
  unfold limit depthOf
  by_cases c : Repair.length (piles n z i) ≤ 2*T
  · have := enough b
    omega
  obtain ⟨l,h⟩ := some_tick a (k:=Repair.length (piles n z i)-(2*T+1)) (by omega)
  have w := (r.tick _ _ h (by omega)).1
  have s := tail_mass b w
  have := h.range
  omega

end Prefixes
end NR53.Repair.Actual.Middle.Veil
