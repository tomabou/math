import GMP.Quick.Bit

/-! # Chronological composition over a binary prefix -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

attribute [local irreducible] Tour.compose

theorem progress (h : Ready L Q bits r t a) (small : L ≤ 2^bits)
    (hi : i < bits+1) {z : Piece} (ok : Follows L Q bits r t i z) :
    Follows L Q bits r t (i+1) (tick (L,bits,t) a i z).1 ∧
      (tick (L,bits,t) a i z).2 ≤ charge bits (t*Q+1) := by
  rcases z with ⟨s,w,b⟩
  have eq : 2^(bits+1-i) = 2^(bits-i)*2 := by
    rw [show bits+1-i = bits-i+1 by omega,pow_succ]
  simp only [Follows,eq,Nat.mul_div_cancel _ (by decide : 0 < 2)] at ok
  obtain ⟨before,div,close,rfl,maps,size⟩ := ok
  have half : 2^(bits-i) ∣ s := (dvd_mul_right _ 2).trans div
  have width : 0 < 2^(bits-i) := by positivity
  have next : bits+1-(i+1) = bits-i := by omega
  by_cases go : s+2^(bits-i) ≤ t
  · have low : bits-i ≤ bits := Nat.sub_le _ _
    have enough : slot bits (s+2^(bits-i)) (bits-i) < a.size := by
      rw [h.valid.size]
      exact slot_lt (by omega) go low
    obtain ⟨m,sz,cost⟩ := carry h small maps size go low half
    rw [joined go enough]
    simp only [Follows,next]
    exact ⟨⟨go,dvd_add half dvd_rfl,by omega,trivial,m,sz⟩,cost⟩
  rw [skipped go]
  simp only [Follows,next]
  exact ⟨⟨before,half,by omega,trivial,maps,size⟩,by unfold charge; omega⟩

end GMP.Tour.Quick
