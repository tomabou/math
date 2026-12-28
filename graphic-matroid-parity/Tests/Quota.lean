import GMP.Capped.Adapter

/-!
# A strict cap at length five

With 31 vertices the integer search yields two. The third regime
also requires the quota times the square of the length to be at most
31. The adapter lowers the quota to one before each table call.

All numerical costs below are projections of the actual charged
routines. The tables themselves can be arbitrary checked programs.
-/

namespace GMP.Quota

/-- Two short phases have lengths three and five. -/
theorem layers :
    Outer.count 31 = (2,81) ∧ Outer.lengthAt 0 = (3,3) ∧
      Outer.lengthAt 1 = (5,3) ∧ Outer.fuel 31 = (16,3) :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem blocks {ℓ a n i j u v : ℕ} (t : ℕ)
    (hi : ℓ ≤ a) (hn : 0 < n) (h : a^i ≤ n^j) (eq : i*t = u) (le : j*t ≤ v) :
    ℓ^u ≤ n^v := by
  have q := Nat.pow_le_pow_left (Nat.le_trans (Nat.pow_le_pow_left hi i) h) t
  rw [← pow_mul,← pow_mul,eq] at q
  exact Nat.le_trans q (Nat.pow_le_pow_right hn le)

/-- Forty blocks suffice to check the large power inequality. -/
theorem third_power {ℓ : ℕ} (hi : ℓ ≤ 5) : ℓ^2000 ≤ 31^999 :=
  blocks (i := 50) (j := 24) 40 hi (by decide) (by decide) (by decide) (by decide)

section BothPhases

variable {ℓ : ℕ} (lo : 3 ≤ ℓ) (hi : ℓ ≤ 5)
include lo hi

theorem thresholds :
    Outer.within 1 8 31 ℓ = (false,17) ∧
      Outer.within 3 13 31 ℓ = (false,25) ∧
      Outer.within 999 2000 31 ℓ = (true,73) := by
  have a : ¬ ℓ^8 ≤ 31^1 :=
    not_le_of_gt ((by decide : (31 : ℕ)^1 < 3^8).trans_le (Nat.pow_le_pow_left lo _))
  have b : ¬ ℓ^13 ≤ 31^3 :=
    not_le_of_gt ((by decide : (31 : ℕ)^3 < 3^13).trans_le (Nat.pow_le_pow_left lo _))
  have c := third_power hi
  simp only [Outer.within_eq,a,b,c,decide_true,decide_false]
  norm_num [Outer.ticks]

/-- In both phases the last accepted integer is two. -/
theorem cutoff (x : ℕ) : x^160 * ℓ^64 ≤ 31^63 ↔ x ≤ 2 := by
  constructor
  · intro accepted
    by_contra large
    have no : (31 : ℕ)^63 < 3^160 * 3^64 := by decide
    exact no.not_ge ((Nat.mul_le_mul (Nat.pow_le_pow_left (show 3 ≤ x by omega) 160)
      (Nat.pow_le_pow_left lo 64)).trans accepted)
  intro h
  exact (Nat.mul_le_mul (Nat.pow_le_pow_left h 160)
    (Nat.pow_le_pow_left hi 64)).trans (by decide)

theorem rounded : Policy.rounded 31 ℓ 160 = 2 :=
  Policy.rounded_eq (by decide) (cutoff lo hi)

theorem probe (x : ℕ) : Outer.quotaTest 160 31 ℓ x = (decide (x ≤ 2),66) := by
  simp only [Outer.quotaTest_eq,cutoff lo hi]
  norm_num [Outer.ticks]

/-- Probes at 16, 8, 4, 2, 3 leave the interval [2,3).
The last iteration stops before making a sixth probe. -/
theorem bisection : Outer.bisect 31 (Outer.quotaTest 160 31 ℓ) = (2,391) := by
  rw [show Outer.quotaTest 160 31 ℓ = fun x => (decide (x ≤ 2),66) from funext (probe lo hi)]
  rfl

theorem configure_at : Outer.configure 31 ℓ = ((ℓ,2,2,false),513) := by
  obtain ⟨a,b,c⟩ := thresholds lo hi
  simp only [Outer.configure,Cost.branch,a,b,c,Bool.false_eq_true,ite_false,ite_true,
    Outer.intermediate,bisection lo hi,Cost.bind]
  rfl

end BothPhases

theorem configured : Outer.configure 31 5 = ((5,2,2,false),513) :=
  configure_at (by decide) le_rfl

theorem parameters : Outer.params 31 5 = (5,2,2,false) :=
  (Outer.configure_spec (by decide : 0 < 31) (by decide : 0 < 5)).1.symm.trans
    (congrArg Prod.fst configured)

theorem third : Capped.third 31 5 := by
  rw [Capped.third,parameters]

theorem range :
    Time.scale 31 (3/13) < (5 : ℝ) ∧ (5 : ℝ) ≤ Time.scale 31 Time.cutoff :=
  (Capped.third_iff (by decide : 0 < 31) (ℓ := 5)).mp third

private theorem second {n ℓ b t : ℕ} {p : Bool} (h : Outer.params n ℓ = (ℓ,b,t,p)) :
    Policy.limit n ℓ = b := congrArg (fun a : Outer.Params => a.2.1) h

theorem original : Policy.limit 31 5 = 2 := second parameters

theorem reduced : Capped.limit 31 5 = 1 := by
  rw [Capped.limit,ite_eq_left third,original]
  rfl

theorem strict :
    31 < Policy.limit 31 5 * 5^2 ∧
      Capped.limit 31 5 * 5^2 ≤ 31 ∧ Capped.cap 31 2 = 1 := by
  rw [original,reduced]
  exact ⟨by decide,by decide,reduced⟩

variable (s : Outer.Board) (h : s.1.1 = 31)
include h

/-- Three and five have the same tag and provisional quota. Only
the second phase hits the extra cap. -/
theorem retained : Capped.choose ((Outer.configure 31 3).1,s) = (2,8) := by
  have eq := configure_at (ℓ := 3) le_rfl (by decide)
  simp only [Capped.choose,eq,h]
  rfl

theorem chosen : Capped.choose ((Outer.configure 31 5).1,s) = (1,8) := by
  simp only [Capped.choose,configured,h]
  rfl

/-- The phase computes its parameters only once. The three binds,
length, configuration and fuel cost 522 before the loop. -/
theorem phase (p : Outer.Backend) :
    let z := Outer.visits (Capped.wrap p) (5,2,2,false) 16 s
    Outer.phase (Capped.wrap p) 1 s = (z.1,z.2+522) := by
  simp only [Outer.phase,h,layers.2.2.1,configured,layers.2.2.2,Cost.bind]
  exact Prod.ext rfl (by dsimp only; omega)

/-- The adapter and its connecting assignment cost nine on each call.
The backend receives the original board and the corrected quota. -/
theorem table (p : Outer.Backend) :
    let z := p.table.run ((5,1,2,false),s)
    (Capped.wrap p).table.run ((Outer.configure 31 5).1,s) = (z.1,z.2+9) := by
  simp only [Capped.wrap,Capped.table,Cost.bind,chosen s h]
  rw [configured]
  simp only [Capped.adjust]
  exact Prod.ext rfl (by dsimp only; omega)

end GMP.Quota
