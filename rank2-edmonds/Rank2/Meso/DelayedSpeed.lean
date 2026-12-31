import Rank2.Meso.Delayed

/-! Interface to requested panels, simultaneous trials, and materialization at the end of an interval. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer Forest.Stripe Forest.Circuit

namespace Delay

variable {m n p a b d s t w H h h₀ c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {L : Matrix (Fin n) (Line m) K} {C S : Mid m K}
    {R : EntryTable m p K} {v u : Probe p K} {x y : Fin m → K}
    {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}

structure Serves (q : Handler m n p a) (g : Gauge K) (h h' c b d w : ℕ)
    (D ε : ℝ) (P : ℕ[X]) (H : ℕ) (A : Held m n p a K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K) : Prop where
  depot : ∀ (x : Fin m → K) (v u : Probe p K),
    Stage.Bounded g h x → Small g h (R*v) → Small g h (R*u) →
    Delayed g q.depot (A,x,R*v,R*u) (Board.place C R v u) x (c*width b) h' (getW c d w)
  left : ∀ (I : Type) [Fintype I] [Online.Address I] (e : I → Line m), Fintype.card I ≤ 8*width m →
    Meets ((q.left I e).run (height g) A) (L.submatrix id e) (getW c d w (Fintype.card I)) h'
  core : ∀ (I : Type) [Fintype I] [Online.Address I] (e : I → Line m), Fintype.card I ≤ 8*width m →
    Meets ((q.core I e).run (height g) A) (C.submatrix id e) (getW c d w (Fintype.card I)) h'
  right : ∀ (I : Type) [Fintype I] [Online.Address I] (e : I → Fin p), Fintype.card I ≤ 8*width m →
    Meets ((q.right I e).run (height g) A) (R.submatrix id e) (getW c d w (Fintype.card I)) h'
  part : ∀ (s : ℕ) (I J : Type) [Fintype I] [Fintype J] [Online.Address I] [Online.Address J] (e : I → Line m) (f : J → Line m),
    s ≤ 8*width m → Fintype.card I ≤ s → Fintype.card J ≤ s →
    Meets ((q.part s I J e f).run (height g) A) (C.submatrix e f) (partW D ε b s) h'
  shift : ∀ (s : ℕ) (σ : Fin s ↪ Fin m) (x y : Fin m → K) (S : Mid m K),
    Stage.Bounded g h x → Stage.Bounded g h y →
    (∀ i, i ∉ Set.range σ → x i = y i) → Resolves C (scales (y-x)) S →
    ∃ (f : Bool) (F : Change m n p s K), (f = true ↔ L*S*R ≠ 0) ∧
      Meets ((q.shift s σ).run (height g) (A,x,y)) (f,F) (shiftW D ε c d w m s) h' ∧
      Applied L C R S σ x y F ∧
      ∀ h₀, Dense g h₀ L C R → Stage.Bounded g h₀ x → Stage.Bounded g h₀ y →
        Low g (P.eval (h₀+H+m)) (Change m n p s) F

structure Charges (ε : ℝ) (c : ℕ) (D : ℝ) (P : ℕ[X]) : Prop where
  lower : 4 ≤ c
  pos : 0 < D
  access : ∀ (m n p b d w H : ℕ), Room m n p b d w H →
    ∀ a ≤ b, ∃ q : Handler m n p a,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (A : Held m n p a K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K),
      Base g h A L C R → Dense g h L C R →
      Serves q g h (P.eval (h+H+m)) c b d w D ε P H A L C R
  materialize : ∀ (m n p b w H : ℕ), n ≤ 4*width m → p ≤ 4*width m →
    0 < b → b ≤ width m → Envelope (8*width m) (8*width m) (8*b) w H →
    ∀ s ≤ m, ∀ a ≤ b+s, ∃ q : Code (Held m n p a) (Tables n p m),
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ) (A : Held m n p a K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K),
      Base g h A L C R →
      Meets (q.run (height g) A) (L,C,R) (applyW c b w s) (P.eval (h+H+m))

def Speed (ε : ℝ) := ∃ (c : ℕ) (D : ℝ) (P : ℕ[X]), Charges ε c D P

end Delay
end Rank2.Meso
