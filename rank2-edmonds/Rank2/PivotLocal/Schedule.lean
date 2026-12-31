import Rank2.PivotLocal.Pass

/-! Three successive passes suffice. They use response widths r^44, r^53, r^56 and panel widths r^200, r^213, r^225. -/
set_option autoImplicit false
set_option exponentiation.threshold 10000
noncomputable section
namespace Rank2.PivotLocal
open Large Matrix Finset Module Run Code Scheme Transfer Pencil Polynomial

variable {d n p m s f w H H' G b h k a t : ℕ}
  {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {v₀ : Data n p m K}
  {z : Fin d → K} {x y x' : Fin m → K} {D D' : Scene n p m K}
  {P : ℕ[X]} {c : Rig s f w H G H'} {q : Local.Improve.Step d n p m}
  {S : Support m} {N : ℕ}
  {δ ε : ℝ} {C Q r i j l B : ℕ} {D₀ : ℝ}

def price (G C : ℕ) (P : ℕ[X]) (d m r a : ℕ) :=
  tax G C P 44 200 d m r a + tax G C P 53 213 d m r a + tax G C P 56 225 d m r a

def length (B r : ℕ) := (B*r^398+1)+(100*r^312+1)+(100*r^294+1)

def cost (B C : ℕ) (D : ℝ) :=
  38 + (Rates.factor B C D + Rates.factor 100 C D + Rates.factor 100 C D)

theorem plan (sup : Supplies Q C G δ) (core : Core d n p m Q δ D₀ P)
    (hn : n ≤ 4*width m) (hp : p ≤ 4*width m) (hδ : 0 < δ) (hD : 0 < D₀) (B : ℕ) :
    let r := Scale.radius Q m
    ∃ (W : Walk d n p m) (t : ℕ),
      Rapid d n p m (B*r^398) (100*r^288) (length B r) t (price G C P d m r) W ∧
      ((38*r^905+t:ℕ):ℝ) ≤ cost B C D₀ * Rates.base r 1198 δ := by
  let r := Scale.radius Q m
  obtain ⟨W₁,t₁,h₁,u₁⟩ := pass sup core hn hp hδ hD B 44 200 398 312 800
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨W₂,t₂,h₂,u₂⟩ := pass sup core hn hp hδ hD 100 53 213 312 294 877
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨W₃,t₃,h₃,u₃⟩ := pass sup core hn hp hδ hD 100 56 225 294 288 904
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  refine ⟨_,_,(h₁.seq h₂).seq h₃,?_⟩
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast Scale.unit Q m
  have hu := (pow_le_pow_right₀ hr (by decide : 905 ≤ 1198)).trans (Rates.pad hr hδ 1198)
  simp only [cost,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hu (by norm_num)) (add_le_add (add_le_add u₁ u₂) u₃)

def constant (B C Q : ℕ) (D ε : ℝ) :=
  cost B C D * ((Q+4:ℕ):ℝ)^(1198+450*(ε/2))

theorem positive (B C Q : ℕ) (hD : 0 < D₀) (ε : ℝ) :
    0 < constant B C Q D₀ ε := by
  unfold constant cost Rates.factor
  positivity

theorem time (hε : 0 < ε) (hD : 0 < D₀) (B C Q m : ℕ) :
    cost B C D₀ * Rates.base (Scale.radius Q m) 1198 (ε/2) ≤
      constant B C Q D₀ ε * (width m:ℝ)^(599/200+ε) := by
  have hr : 0 < (Scale.radius Q m:ℝ) := by
    exact_mod_cast (Scale.unit Q m : 0 < Scale.radius Q m)
  unfold constant Rates.base
  rw [mul_assoc (cost ..),← Real.rpow_natCast,← Real.rpow_add hr, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left (Scale.growth Q m hε)
    (by unfold cost Rates.factor; positivity)

end Rank2.PivotLocal
