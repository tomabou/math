import FastLDMI.Adapt.Done

/-!
# Composing adaptive changes using a short factor

A sequence of hub additions has matrix I + E V where E inserts the
hub indices. The indices need not be distinct. To append a second
sequence, apply its factor to every row of V, then stack both factors.
This avoids any matrix inversion.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}
variable {l : Fin (early k) → Stage K n} {r₁ : Fin (late k) → Stage K n}
  {L : Rect K (early k) n} {R : Rect K (late k) n}

def tap (w : Fin k → Stage K n) (x : Fin n → K) (i : Fin k) := x (w i).hub
def boost (w : Fin k → Stage K n) (V : Rect K k n) (x : Fin n → K) :=
  x + tap w x ᵥ* V

def Boosts (w : Fin k → Stage K n) (V : Rect K k n) : Prop :=
  ∀ x, boost w V x = travel w x k

def samples (w : Fin k → Stage K n) (X : Rect K m n) : Rect K m k :=
  X.submatrix id fun i => (w i).hub

def spread (w : Fin k → Stage K n) (V : Rect K k n) (X : Rect K m n) :=
  X + samples w X * V

theorem tap_vec (w : Fin k → Stage K n) (X : Rect K m n) (x : Fin m → K) :
    tap w (x ᵥ* X) = x ᵥ* samples w X := rfl

theorem boosts_row (h : Boosts w V) (X : Rect K m n) (i : Fin m) :
    spread w V X i = travel w (X i) k := h (X i)

theorem split_stack (l : Fin (early k) → Stage K n) (r₁ : Fin (late k) → Stage K n)
    (L : Rect K (early k) n) (R : Rect K (late k) n) (x : Fin n → K) :
    tap (merge (k:=k) l r₁) x ᵥ* stack L R =
      tap l x ᵥ* L + tap r₁ x ᵥ* R := by
  ext j
  rw [vecMul,dotProduct,split_sum]
  simp only [tap,Sweep.stack,Matrix.of_apply,merge_before,merge_after]
  rfl

theorem Boosts.merge (a : Boosts l L) (b : Boosts r₁ R) :
    Boosts (Sweep.merge (k:=k) l r₁) (stack (spread r₁ R L) R) := by
  intro x
  unfold travel
  rw [trace_merge]
  change _ = travel r₁ (travel l x (early k)) (late k)
  rw [← a x,← b,boost,split_stack,spread,vecMul_add,← vecMul_vecMul,← tap_vec,boost,boost]
  rw [show tap r₁ (x + tap l x ᵥ* L) = tap r₁ x + tap r₁ (tap l x ᵥ* L) from rfl,
    add_vecMul]
  ac_rfl

theorem Boosts.singleton (w : Fin 1 → Stage K n) :
    Boosts w (of fun i => -(w i).rho) := by
  intro x
  ext j
  change _ = trace Stage.act w x ((0 : Fin 1).val+1) j
  rw [boost,trace_step]
  simp [tap,Stage.act,trace,vecMul,dotProduct,sub_eq_add_neg]

theorem Boosts.empty (w : Fin 0 → Stage K n) (V : Rect K 0 n) : Boosts w V := by
  intro x
  ext j; simp [boost,travel,trace]

end
end FastLDMI.Adapt
