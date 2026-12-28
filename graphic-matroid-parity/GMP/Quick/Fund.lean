import GMP.Quick.Overhead

/-! # Reserves for every day of one near batch -/

namespace GMP.Tour.Quick

open GMP.Cost GMP.Reduction.ArrayCode GMP.Tour.History

variable {E F : Type} [Field F] [DecidableEq F]
variable {L Q bits n m t s i j : ℕ} {r : Times} {a : Store}
  {D : Data} {p : Table} {x : ℕ} {G : Instance (Fin n) (Fin m)}
  {rot : ℕ → ℕ} {onTree : ℕ → Bool}

open GMP.Panels GMP.Queries GMP.Time
variable {k ℓ e C : ℕ}


theorem count (t ℓ : ℕ) (pos : 0 < ℓ) :
    (t+1)*(t*Tracks.wall (2*t*ℓ)+1) ≤ 130*(ℓ*(t+2)^140) := by
  have near : (t+1)*(t*Tracks.wall (2*t*ℓ)+1) ≤ 130*(ℓ*(t+2)^3) := by
    obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [Nat.succ_eq_add_one]
    unfold Tracks.wall Tracks.capacity
    ring_nf
    omega
  exact near.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (by decide))))

def rebuild (C e n ℓ b : ℕ) :=
  C * (Time.width n+1)^e * Thick.radix n * (b*Tracks.wall (2*b*ℓ)+1)

private theorem shuffle (C w R Z : ℕ) : C*w*R*(130*Z) = C*130*(w*R*Z) := by ring

attribute [local irreducible] Capped.cap Thick.radix Time.width Tracks.wall

theorem fund (C e : ℕ) : ∃ D : ℕ, ∀ {n m k}, Budget.Shape n m k →
    scale n cutoff < ((2*k+1 : ℕ):ℝ) →
    let b := Capped.cap n k
    (b+1) * rebuild C e n (2*k+1) b ≤ D*m := by
  obtain ⟨J,est⟩ := dense e
  refine ⟨C*130*J,?_⟩
  intro n m k sh lo
  let b := Capped.cap n k
  let L := 2*k+1
  have size : Time.size n L = b+2 := by
    have eq : b = nearCap n L := by
      unfold b Capped.cap
      exact (Capped.near sh.vertices (Nat.succ_pos _) lo (Outer.below_sqrt sh.short)).2
    rw [Time.size,eq]
  have bound := est sh lo
  change (Time.width n+1)^e * Thick.radix n * (L*Time.size n L^140) ≤ J*m at bound
  rw [size] at bound
  calc
    _ = C*(Time.width n+1)^e*Thick.radix n*((b+1)*(b*Tracks.wall (2*b*L)+1)) := by
      change (b+1)*rebuild C e n L b = _
      unfold rebuild
      rw [Nat.mul_left_comm]
    _ ≤ C*(Time.width n+1)^e*Thick.radix n*(130*(L*(b+2)^140)) :=
      Nat.mul_le_mul_left _ (count b L (Nat.succ_pos _))
    _ = (C*130)*((Time.width n+1)^e*Thick.radix n*(L*(b+2)^140)) := shuffle _ _ _ _
    _ ≤ (C*130)*(J*m) := Nat.mul_le_mul_left _ bound
    _ = _ := by rw [Nat.mul_assoc (C*130)]

end GMP.Tour.Quick
