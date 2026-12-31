import Rank2.Index.Fuse

/-! Joining two projective row labels. The parent pivot is one of the
child pivots. Tree depth does not inflate pivot bit size. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}

variable {U V : Type} {L : Matrix I U K} {R : Matrix I V K}
    {p q : I → K} {f t : I → I}

def pick (x y : K) := if x = 0 then y else x
def top (x y : K) := x / pick x y
def bot (x y : K) := y / pick x y

theorem pick_zero (x y : K) : pick x y = 0 ↔ x = 0 ∧ y = 0 := by
  by_cases h : x = 0 <;> simp [pick,h]

theorem pick_mul {c : K} (hc : c ≠ 0) (x y : K) : pick (c*x) (c*y) = c * pick x y := by
  simp [pick,hc,mul_ite]

theorem top_mul {c : K} (hc : c ≠ 0) (x y : K) : top (c*x) (c*y) = top x y := by
  rw [top,top,pick_mul hc,mul_div_mul_left _ _ hc]

theorem bot_mul {c : K} (hc : c ≠ 0) (x y : K) : bot (c*x) (c*y) = bot x y := by
  rw [bot,bot,pick_mul hc,mul_div_mul_left _ _ hc]

theorem pick_top (x y : K) : pick x y * top x y = x := by
  by_cases hh : pick x y = 0
  · obtain ⟨rfl,rfl⟩ := (pick_zero ..).mp hh
    simp [top]
  · rw [top,mul_div_cancel₀ _ hh]

theorem pick_bot (x y : K) : pick x y * bot x y = y := by
  by_cases hh : pick x y = 0
  · obtain ⟨rfl,rfl⟩ := (pick_zero ..).mp hh
    simp [bot]
  · rw [bot,mul_div_cancel₀ _ hh]

def Glue (p q : I → K) (f t u : I → I) :=
  ∀ i j, u i = u j ↔ (f i = f j ∧ t i = t j) ∧
    (top (p i) (q i) = top (p j) (q j) ∧ bot (p i) (q i) = bot (p j) (q j))

theorem joined {k : I → I} (hL : Shape L p f) (hR : Shape R q t) (h : Glue p q f t k) :
    Shape (fromCols L R) (fun i => pick (p i) (q i)) k where
  zero i := by simp only [pick_zero,hL.zero,hR.zero,Sum.forall,fromCols_apply_inl,fromCols_apply_inr]
  rel i j c hc := by
    simp only [Sum.forall,fromCols_apply_inl,fromCols_apply_inr,hL.rel _ _ _ hc,hR.rel _ _ _ hc,h i j]
    constructor
    · rintro ⟨⟨hf,hp⟩,ht,hq⟩
      rw [hp,hq]
      exact ⟨⟨⟨hf,ht⟩,top_mul hc _ _,bot_mul hc _ _⟩,pick_mul hc _ _⟩
    · rintro ⟨⟨⟨hf,ht⟩,ha,hb⟩,hp⟩
      refine ⟨⟨hf,?_⟩,ht,?_⟩
      · exact (pick_top (p i) (q i)).symm.trans (by rw [hp,ha,mul_assoc,pick_top])
      · exact (pick_bot (p i) (q i)).symm.trans (by rw [hp,hb,mul_assoc,pick_bot])


omit [DecidableEq K] in
theorem unit_shape (p : I → K) (i₀ : I) :
    Shape (replicateCol Unit p) p (fun _ => i₀) where
  zero i := by simp
  rel i j c _ := by simp

end Rank2.Keys
