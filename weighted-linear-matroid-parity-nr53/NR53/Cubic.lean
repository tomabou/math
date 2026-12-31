import NR53.RootWidth

/-! O.3. Selecting an integer batch size by a paid index scan. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*}

def cubefloor (m : ℕ) : ℕ :=
  scan 0 (fun j k => if m < (j+1)*(j+1)*(j+1) then k else j+1) m

theorem cube_self (t : ℕ) : t ≤ t^3 := by
  exact Nat.le_self_pow (by decide) t

theorem le_cubefloor {t m : ℕ} : t ≤ cubefloor m ↔ t^3 ≤ m := by
  let f := fun (j k : ℕ) => if m < (j+1)*(j+1)*(j+1) then k else j+1
  have eq (n : ℕ) : t ≤ scan 0 f n ↔ t ≤ n ∧ t^3 ≤ m := by
    induction n with
    | zero =>
      simp only [scan]
      exact ⟨fun h => ⟨h,by rw [show t = 0 by omega]; simp⟩,And.left⟩
    | succ n ih =>
      rw [scan]
      unfold f at *
      split
      · rename_i bad
        rw [ih]
        have h : m < (n+1)^3 := by rw [pow_succ,pow_two]; exact bad
        exact ⟨fun g => ⟨by omega,g.2⟩, fun g =>
          ⟨by by_contra! u; exact Nat.not_le_of_lt h
                ((Nat.pow_le_pow_left u 3).trans g.2),g.2⟩⟩
      · rename_i small
        have h : (n+1)^3 ≤ m := by rw [pow_succ,pow_two]; omega
        exact ⟨fun g => ⟨g,(Nat.pow_le_pow_left g 3).trans h⟩,And.left⟩
  exact (eq m).trans ⟨And.right,fun h => ⟨(cube_self t).trans h,h⟩⟩

theorem cubic_le (m : ℕ) : cubefloor m ^ 3 ≤ m := le_cubefloor.mp le_rfl

theorem cubic_lt (m : ℕ) : m < (cubefloor m + 1) ^ 3 :=
  lt_of_not_ge (fun h => (Nat.not_succ_le_self _) (le_cubefloor.mpr h))

theorem cubic_pos {m : ℕ} (h : 0 < m) : 0 < cubefloor m :=
  le_cubefloor.mpr h

theorem cubic_bound {m : ℕ} (h : 0 < m) : m ≤ 8*cubefloor m ^ 3 := by
  have : cubefloor m + 1 ≤ 2*cubefloor m := by have := cubic_pos h; omega
  apply (cubic_lt m).le.trans
  simpa only [mul_pow,show 2^3=8 by decide] using Nat.pow_le_pow_left this 3

theorem cubic_sq (m : ℕ) : cubefloor m ^ 2 ≤ m := by
  by_cases hm : m = 0
  · simp [hm,cubefloor,scan]
  exact (Nat.pow_le_pow_right (cubic_pos (by omega : 0 < m)) (by decide : 2 ≤ 3)).trans
    (cubic_le m)

theorem cubic_rpow (m : ℕ) : (cubefloor m:ℝ) ≤ (m:ℝ)^((1:ℝ)/3) := by
  have h : ((cubefloor m:ℝ)^3) ≤ (m:ℝ) := by exact_mod_cast cubic_le m
  have ht := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/3)
  rwa [← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    show ((3:ℕ):ℝ)*(1/3) = 1 by norm_num,Real.rpow_one] at ht

theorem paid_cubefloor (F : Type) [Field F] [DecidableEq F] (m : I → ℕ)
    {T : I → ℝ} (h : Budget T) (le : ∀ i, (m i:ℝ) ≤ T i) :
    Paid F m (fun i => cubefloor (m i)) T := by
  let s := fun i => scan 0 (fun j k => if m i < (j+1)*(j+1)*(j+1) then k else j+1)
  apply Paid.loop (s := s) h (U := fun _ => 1) (fun _ => le_rfl) 1
    (by simpa using le) Paid.input ((Fixed.num 0).paid _ h)
  have x := Fixed.var (F := F) (X := (ℕ × ℕ) × ℕ)
  have j := x.fst.snd.inc (.num 1)
  exact (Fixed.by_test (x.fst.fst.lt ((j.times j).times j)) x.snd j).paid _
    (fun _ => le_rfl)

end NR53
