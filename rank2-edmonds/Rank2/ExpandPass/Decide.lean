import Rank2.ExpandPass.Short

/-! A reached group whose support is disjoint from all previously
kept groups can be adjudicated without revisiting any earlier search. -/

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


omit [DecidableEq K] in
theorem end_bad (hv : Lens.Verdict B D₂ (l.flat.axis (i,α)) S (some β)) :
    ¬ Clip B D₂ S (l.flat.axis (i,α)) :=
  fun hh => hv ((Lens.parts D₂).mp hh β)

theorem decide_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (hy : Lens.pairOK g ρ.t B l E Y) (R : Fin (2*m) → Fin (2*m) → Fin (2*m))
    (ht : Reached B l.flat k i t) :
    Pays g (decideTrail a₀ l.page i t.area E) (state z B D₂ l R Y)
      (Decided g ρ k z B D₂ l R Y i t.area E (due k ρ l.page i)) ρ.peak := by
  have hb := consult_nn hc l.page i
  unfold decideTrail
  apply (Yard.room_ok (h:=ρ.peak) g (W:=State d m) (state z B D₂ l R Y) k t.area).bind_same
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  simp only [decide_eq_true_iff]
  split
  next hS =>
    apply (last_core_ok hc hs i hS.le Y R).bind_same
    rintro (_|⟨α,β⟩) y w ⟨rfl,hv,hw⟩
    · apply (judge_ok hc hs hy R ht.trace.pocket hS (ht.exhausted hS) hv).change
      rintro (_|f) y c ⟨hy',hp,hq⟩
      · exact ⟨hy',hp,by unfold due budget;linarith⟩
      exact ⟨hy',hp,by unfold due budget;linarith⟩
    apply Pays.label
    have hh := end_bad (α:=α) (β:=β) (B:=B) (l:=l) (i:=i) (S:=t.area) (D₂:=D₂) hv
    exact ⟨⟨Jobs.stop_ok hS.le hh,rfl,disjoint_empty_right _,rfl⟩,
      ⟨Y,rfl,by simpa [Jobs.stop] using hy⟩,
      by unfold due budget; linarith [Nat.cast_nonneg (α:=ℝ) (Lens.fixW m ρ.sort)]⟩
  next hn =>
    exact Pays.label ⟨rfl,fun h => (hn h).elim,by unfold due budget;linarith [running_nn hc]⟩

end Round
end Rank2.Local
