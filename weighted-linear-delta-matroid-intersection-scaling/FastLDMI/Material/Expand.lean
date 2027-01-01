import FastLDMI.Material.Prefix

/-!
# A correctness invariant through the serialization

The core yields the exact physical table. Every not-yet-allocated
scratch coordinate has zero row and column.
-/

namespace FastLDMI.Material

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}
variable {A B : Sq K n} {q : Fin k → Fin n} {S : Scheme K k n} {X Y : Rect K k n}

variable {a : ℕ} {h : m ≤ n} {v : Instruction K m} {xs ys : Program K m}

theorem ordinary_core (h : m ≤ n) (A : Sq K n) (i : Fin m)
    (r : Fin m → K) (z : Flags m) :
    (firstAxes h).core (execute A (expand h a (.ordinary i r z))) =
      (fork i r)ᵀ * (firstAxes h).core A * fork i r := by
  let b := firstAxes h
  change b.core ((fork (b.pos i) (b.extend r))ᵀ * A * fork (b.pos i) (b.extend r)) = _
  ext x y
  simp only [b,Layout.core,submatrix_apply,right_fork,fork_column,(prefix_valid h).extend]

theorem ordinary_free (h : m ≤ n) (i : Fin m) (r : Fin m → K)
    (z : Flags m) (s : m ≤ a) (e : Free A a) :
    Free (execute A (expand h a (.ordinary i r z))) (a+1) := by
  intro j t
  have p : (firstAxes h).extend r j = 0 := by
    simp [Layout.extend,prefix_free h (show m ≤ j.val by omega)]
  apply blank_congr (V:=fork ((firstAxes h).pos i) ((firstAxes h).extend r)) (e j (by omega))
  intro G x
  rw [right_fork,p,mul_zero,add_zero]

theorem write_core (h : m ≤ n) (A : Sq K n) (w : Ink K m) :
    (firstAxes h).core (paint A (insertInk h w)) = paint ((firstAxes h).core A) w := by
  ext i j
  simp only [Layout.core,submatrix_apply,paint_eq,amount,insertInk,
    (prefix_valid h).injective.eq_iff]

theorem write_free (h : m ≤ n) (w : Ink K m) (s : m ≤ a) (e : Free A a) :
    Free (paint A (insertInk h w)) a := by
  intro j t i
  have g (u : Fin m) : j ≠ (firstAxes h).pos u := by
    intro y
    have := (prefix_valid h).read u
    rw [← y,prefix_free h (s.trans t)] at this
    contradiction
  simp [paint_eq,amount,insertInk,g,(e _ t i).1,(e _ t i).2]

theorem expand_spec (h : m ≤ n) (s : m ≤ a) (free : Free A a) (cap : a+v.width ≤ n) :
    (firstAxes h).core (execute A (expand h a v)) = v.apply ((firstAxes h).core A) ∧
    Free (execute A (expand h a v)) (a+v.width) := by
  cases v with
  | add w => exact ⟨write_core h A w,write_free h w s free⟩
  | ordinary i r z => exact ⟨ordinary_core h A i r z,ordinary_free h i r z s free⟩
  | many k g R =>
    change a+k ≤ n at cap
    have y := allocation h s cap
    rw [expand,dif_pos cap]
    refine ⟨y.payload (effect_lift g R) (fun i => free _ (Nat.le_add_right ..)),?_⟩
    intro j t
    change a+k ≤ j.val at t
    apply y.remains g R (prefix_free _ (by omega)) _ (free j (by omega))
    intro i eq
    have e : a+i.val = j.val := congrArg Fin.val eq
    omega

theorem compile_spec (h : m ≤ n) (s : m ≤ a) (free : Free A a) (cap : a+width xs ≤ n) :
    (firstAxes h).core (execute A (compile h a xs)) = applyList ((firstAxes h).core A) xs := by
  induction xs generalizing A a with
  | nil => rfl
  | cons v xs ih =>
    change a+(v.width+width xs) ≤ n at cap
    obtain ⟨z,w⟩ := expand_spec h s free (v:=v) (by omega)
    rw [compile,execute_append,ih (by omega) w (by omega),z]
    rfl

end
end FastLDMI.Material
