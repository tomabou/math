import Rank2.Meso.Delayed

/-! Start a fresh interval. The two empty inner tables have only row handles, and the two empty outer tables have no rows. -/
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
    {A : Held m n p a K} {F : Change m n p s K}

omit [DecidableEq K] in
theorem Dense.low (he : Dense g h L C R) : Low g h (Tables n p m) (L,C,R) :=
  ⟨he.left,he.core,he.right⟩

omit [DecidableEq K] in
theorem Base.low (he : Base g h A L C R) : Low g h (Held m n p a) A :=
  ⟨he.dense.low,he.factors⟩

def init (m n p : ℕ) : Code (Tables n p m) (Held m n p 0) :=
  .pair .arg (.pair (matrix fun _ _ => .lit false) (.pair (matrix fun _ _ => .lit false)
    (.pair (matrix fun _ _ => .lit false) (matrix fun _ _ => .lit false))))

theorem init_ok (hn : n ≤ 4*width m) (hd : Dense g h L C R) :
    ∃ A, Meets ((init m n p).run (height g) (L,C,R)) A (12*width m) 0 ∧ Base g h A L C R := by
  let ξ : Tables n p m K := (L,C,R)
  have left (I : Type) [Fintype I] :
      Cost g (matrix fun _ _ => .lit false : Code (Tables n p m) (Mat I (Line 0)))
        ξ (0 : Matrix I (Line 0) K) (matCost (Fintype.card I) (Fintype.card (Line 0)) 0) 0 := by
    apply Cost.matrix
    exact fun _ j => Fin.elim0 j.1
  have right (J : Type) [Fintype J] :
      Cost g (matrix fun _ _ => .lit false : Code (Tables n p m) (Mat (Line 0) J))
        ξ (0 : Matrix (Line 0) J K) (matCost (Fintype.card (Line 0)) (Fintype.card J) 0) 0 := by
    apply Cost.matrix
    exact fun i => Fin.elim0 i.1
  have hh := (left (Fin n)).pair ((left (Line m)).pair ((right (Line m)).pair (right (Fin p))))
  have ht : Meets ((Code.arg : Code (Tables n p m) _).run (height g) ξ) ξ 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  refine ⟨_,(pair_meets ht hh.run).weaken ?_ (by simp),hd,hh.low.mono (by simp),?_,?_,?_⟩
  · simp only [matCost,Fintype.card_fin,line_size]
    unfold width at *
    omega
  all_goals ext i j; simp [ξ,Matrix.mul_apply]; rfl

end Delay
end Rank2.Meso
