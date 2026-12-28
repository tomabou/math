import GMP.Panels.DivideCross

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

open UMP.Shell.Chain

variable {R : Type} [DecidableEq R] [Fintype R] {M : Matrix (V I R) (V I R) Bit}
  {U : Finset (V I R)}

variable {L : V I R → ℕ} {k : ℕ}

structure Road (M : Matrix (V I R) (V I R) Bit) (L : V I R → ℕ) (k : ℕ)
    : Prop extends Graded L k where
  grade : ∀ x y, M x y ≠ 0 → L x + L y = 2*k+1
  reg : M.det ≠ 0
  two : Fintype.card R = 2

def Lane (L : X → ℕ) (d : ℕ) (p : X × X) :=
  L p.1 = d ∧ L p.2 = d ∧ p.1 ≠ p.2

namespace Road

variable (W : Road M L k)
include W

theorem count {j : ℕ} (bound : j ≤ 2*k+1) : (layer L j).card = 2 :=
  (W.same_card W.reg W.grade bound).trans W.two

theorem pair_at {j : ℕ} (bound : j ≤ 2*k+1) : ∃ p, Lane L j p := by
  obtain ⟨x,y,ne,e⟩ := Finset.card_eq_two.mp (W.count bound)
  exact ⟨(x,y),layer_iff.mp (by rw [e]; exact mem_insert_self _ _),
    layer_iff.mp (by rw [e]; exact mem_insert_of_mem (mem_singleton_self _)),ne⟩

theorem center : ∃ i, Lane L (k+1) (inl i,inr (inl i)) := by
  obtain ⟨⟨x,y⟩,hx,_,_⟩ := W.pair_at (j := k+1) (by omega)
  change L x = k+1 at hx
  rcases x with i|(i|r)
  · exact ⟨i,hx,by have := W.pair i; dsimp; omega,by simp⟩
  · exact ⟨i,by have := W.pair i; dsimp; omega,hx,by simp⟩
  rw [W.root] at hx
  omega

theorem opposite {i : V I R} {j : ℕ} (hit : L i = j+1) :
    L (mate i) = 2*k+1-j := by
  rcases i with t|(t|r)
  · rw [mate]; have := W.pair t; omega
  · rw [mate]; have := W.pair t; omega
  rw [W.root] at hit
  omega

theorem reverse {p : V I R × V I R} {j : ℕ} (e : Lane L (j+1) p) :
    Lane L (2*k+1-j) (mate p.1,mate p.2) := by
  have inv : Function.Involutive (mate (I := I) (R := R)) := by rintro (i|i|r) <;> rfl
  exact ⟨W.opposite e.1,W.opposite e.2.1,inv.injective.ne e.2.2⟩

theorem minor {p q : V I R × V I R} {j : ℕ} (bound : j ≤ k)
    (high : Lane L (2*k+1-j) p) (low : Lane L j q) :
    UMP.Root.Cross (M p.1) (M p.2) q.1 q.2 :=
  contact W.reg W.grade (W.count (j := j) (by omega)) (by omega : 2*k+1-j+j = 2*k+1)
    high.1 high.2.1 high.2.2 low.1 low.2.1 low.2.2

end Road

end GMP.Panels.Subdivision
