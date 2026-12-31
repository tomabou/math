import Rank2.Jet.First
/-! The order reported by the scan is the first nonzero order and
the cost is bounded by the number of completed or attempted steps. -/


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

namespace Sweep
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}

open Internal Code Large Large.Flow
variable {θ : Line m → Bool} {b₁ b₂ b₃ t₁ t₂ t₃ : ℕ} {W : Wire}

variable [DecidableEq K] {u₀' : Dom S → K} 

variable {N t : ℕ} {δ : Fin 2}


theorem search_ok (hx : Within S x) (hz : Stage.Bounded g h x) (hb : Small g h B)
    (hi : i ∈ S) (δ : Fin 2) (u : T → K)
    (hs : Smooth g (now S (jet B x a n)) (level (loss S) n h))
    (h₀ : ∀ p < n, ¬ Hits (jet B x a p) i) (ht : n+t = N) :
    ∃ pk, Seen B x a i N pk ∧ Holds (search hi δ t n) (height g)
      ((B,x,u),now S (jet B x a n)) (entry B x a i δ pk) pk
      (firstW (loss S) t) (guardH (loss S) N h) := by
  induction t generalizing n with
  | zero =>
    rw [search]
    refine ⟨none,?_,?_⟩
    · rw [Nat.add_zero] at ht
      subst n;exact h₀
    exact (exec_spec (Cost.lit _ _ false).run _).weaken (by unfold firstW;omega)
      (by unfold guardH;omega)
  | succ t ih =>
    have hne : n < N := by omega
    have h₁ := level_mono hne.le (le_refl (loss S)) (le_refl h)
    have h₂ := level_mono (show n+1 ≤ N from hne) (le_refl (loss S)) (le_refl h)
    have hv := (read_ok hi δ ((B,x,u) : Base m K) (jet B x a n) hs).run
    have ht₀ := (read_ok hi 0 ((B,x,u) : Base m K) (jet B x a n) hs).test.run
    have ht₁ := (read_ok hi 1 ((B,x,u) : Base m K) (jet B x a n) hs).test.run
    rw [search]
    by_cases h₃ : jet B x a n (i,0) = 0
    · rw [decide_eq_true h₃] at ht₀
      by_cases h₄ : jet B x a n (i,1) = 0
      · rw [decide_eq_true h₄] at ht₁
        obtain ⟨hm,hf⟩ := move_ok hx hz hb hs u
        rw [←level_step] at hm hf
        have he : ∀ p < n+1, ¬ Hits (jet B x a p) i := by
          intro p hp
          rcases (by omega : p < n ∨ p = n) with hp'|rfl
          · exact h₀ _ hp'
          exact (miss_iff ..).mpr ⟨h₃,h₄⟩
        obtain ⟨pk,ha,hk⟩ := ih hf he (by omega)
        exact ⟨pk,ha,(test_yes ht₀ (test_yes ht₁
          ((exec_spec hm ()).bind (f:=fun _ => search hi δ t (n+1)) hk))).weaken
            (by unfold firstW;rw [Nat.succ_mul];omega) (by unfold guardH;omega)⟩
      · rw [decide_eq_false h₄] at ht₁
        exact ⟨some (n,1),⟨hne,⟨⟨1,h₄⟩,h₀⟩,h₄⟩,
          (test_yes ht₀ (test_no ht₁ (exec_spec hv _))).weaken
            (by unfold firstW;rw [Nat.succ_mul];omega) (by unfold guardH;omega)⟩
    · rw [decide_eq_false h₃] at ht₀
      exact ⟨some (n,0),⟨hne,⟨⟨0,h₃⟩,h₀⟩,h₃⟩,
        (test_no ht₀ (exec_spec hv _)).weaken (by unfold firstW;rw [Nat.succ_mul];omega)
          (by unfold guardH;omega)⟩

end Sweep
end Rank2.Local

