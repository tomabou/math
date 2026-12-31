import Rank2.Internal.YardRoom
import Rank2.ExpandPass.Questions

/-! Grow one group until either the target size or exhaustion is
reached. The variable bill depends on the actual number of insertions. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable [DecidableEq K] {t t' : Trail m} {c₁ c₂ : Cause m}

open Forest
variable {W W' : Wire} {x₀ : W K} {y₀ : W' K} {L : Type} {a₁ b₁ : ℝ}

variable {V : Line m → Line m → K} {s₀ : Layout m (k^2)}


def pursue (a : Gear d m k) (C : Route m) (i : Fin m) :
    ℕ → Trail m → Watch (State d m) (Trail m)
  | 0,t => Flow.label t
  | n+1,t =>
    (Yard.room k t.area).bind fun b => if b then (grow a C i t.area).bind fun o =>
      match o with
      | none => Flow.label t
      | some (α,e) => pursue a C i n (t.add α e)
    else Flow.label t

structure Reached (B : Mid m K) (H : Flat m K) (k : ℕ) (i : Fin m) (t : Trail m) : Prop where
  trace : Trace B H k i t
  exhausted : t.area.card < k^2 → Exhausted B H i t.area

def allowance (m k : ℕ) (ρ : Rates) (t : Trail m) :=
  ((t.spent k:ℝ)+1)*budget m k ρ

theorem pursue_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (ht : Trace B l.flat k i t) (hy : Lens.pairOK g ρ.t B l E Y)
    (hn : k^2 ≤ t.spent k+n) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (pursue a₀ l.flat.toRoute i n t) (state z B D₂ l R Y)
      (fun s y w => y = state z B D₂ l R Y ∧ Reached B l.flat k i s ∧
        w + (t.spent k:ℝ)*budget m k ρ ≤ allowance m k ρ s) ρ.peak := by
  have hu := running_nn hc
  induction n generalizing t with
  | zero =>
    rw [pursue]
    exact Pays.label ⟨rfl,⟨ht,fun he => by unfold Trail.spent at hn;omega⟩,
      by unfold allowance budget;linarith⟩
  | succ n ih =>
    rw [pursue]
    apply (Yard.room_ok (h:=ρ.peak) g (W:=State d m) (state z B D₂ l R Y) k t.area).bind_same
    rintro _ _ _ ⟨rfl,rfl,rfl⟩
    simp only [decide_eq_true_iff]
    split
    next he =>
      apply (grow_core_ok hc hs i he.le hy R).bind_same
      rintro (_|⟨α,e⟩) y w ⟨rfl,hs',hw⟩
      · apply Pays.label
        exact ⟨rfl,⟨ht,fun _ => Lens.off_none hs'⟩,by unfold allowance budget;linarith⟩
      obtain ⟨ht',he'⟩ := ht.advance (α:=α) (e:=e) he hs'
      apply (ih ht' (by omega)).change
      rintro s z c ⟨hz,hg,hh⟩
      rw [he',Nat.cast_add,Nat.cast_one] at hh
      exact ⟨hz,hg,by unfold budget at hh ⊢; linarith only [hw,hh]⟩
    next he =>
      exact Pays.label ⟨rfl,⟨ht,fun h => (he h).elim⟩,by unfold allowance budget;linarith⟩

def expand (a : Gear d m k) (C : Route m) (i : Fin m) :=
  pursue a C i (k^2) (Trail.seed C i)

theorem expand_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (i : Fin m) (hy : Lens.pairOK g ρ.t B l E Y)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (expand a₀ l.flat.toRoute i) (state z B D₂ l R Y)
      (fun s y w => y = state z B D₂ l R Y ∧ Reached B l.flat k i s ∧
        w ≤ allowance m k ρ s) ρ.peak := by
  apply (pursue_ok hc hs (initial B l.flat k i) hy (n:=k^2) (Nat.le_add_left ..) R).change
  rintro s y w ⟨he,ht,hw⟩
  exact ⟨he,ht,(le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (budget_nn hc))).trans hw⟩

end Round
end Rank2.Local
