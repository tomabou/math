import FastLDMI.Global.Marked.Family

/-! # Adding the rebuilding, pivot, search and positive repricing tariffs -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Tier.Emit
variable {ε : ℝ} {m i : ℕ} [DecidableEq K] {z : Label m i}
    {f r : ℕ → ℕ}

def rate (q : Arithmetic ε) (f r : ℕ → ℕ) (N : ℕ) :=
  500 + Cache.rate q.schur q.menu ε N + pivotRate q.schur q.menu ε N + f N + r N

theorem rated (q : Arithmetic ε) (a : Series f ε) (b : Series r ε) :
    Series (rate q f r) ε :=
  ((((Cache.profile q.valid).initial 500).together (profile q.valid)).together a).together b

theorem rebuild (q : Arithmetic ε) (f r : ℕ → ℕ) :
    Cache.rate q.schur q.menu ε N*N*M ≤ rate q f r N*N*M :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by unfold rate; omega))

theorem funded (q : Arithmetic ε) (h : Geometry m i N u z)
    {p : Handler (Term m i) (Fin i) K} {s : Side (Term m i) (Fin i) K} {τ₁ : ℕ}
    {j k : ℕ} (a : j ≤ f N*N*z.M) (b : k ≤ r N*N*z.M)
    (w : Handles p N z.M (largeLimit N) τ j) (x : Side.Valid s p z N (largeLimit N) τ₁ k) :
    Budget (control q.kernels p s) z N (largeLimit N) τ τ₁ (rate q f r N*N*z.M) := by
  have y := h.size.large
  have e : 500*N ≤ rate q f r N*N*z.M :=
    (Nat.mul_le_mul_right _ (show 500 ≤ rate q f r N from by unfold rate; omega)).trans
      (Nat.le_mul_of_pos_right _ z.large)
  have p₀ : Pivots (K:=K) (both m i) q.kernels z.M
      (pivotRate q.schur q.menu ε N * N * z.M) := pivots h.size q.valid
  refine ⟨h.pos,?_,?_,by change (both m i).len ≤ N; omega,h.size.cover,e,
    ⟨j,a.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)),w⟩,
    ⟨k,b.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)),x⟩,
    ⟨_,Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_),p₀⟩⟩
  · change (ordinal _).len ≤ N
    rw [ordinal_len]
    exact h.terms
  · change (ordinal i).len ≤ N
    rw [ordinal_len]
    exact h.pairs
  all_goals unfold rate; omega

end
end FastLDMI.Global.Marked
