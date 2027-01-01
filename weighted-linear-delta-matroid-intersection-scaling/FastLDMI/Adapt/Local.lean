import FastLDMI.Adapt.Done

/-!
# In-place action on a listed support

The coefficient is read before modifying any coordinate. One update
per member suffices because the support list contains no repetitions.
A zero coefficient avoids the entire traversal.
-/

namespace FastLDMI.Adapt

open Matrix Finset LDMI Polar Polar.Frontier MM MM.Schur TimeSplit Sweep
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {m n k r p H u M N : ℕ} {d : Bank} {C ε : ℝ}
  {i j b : Fin n} {t s : Fin k} {f g x y : Fin n → K}
  {q : Fin n → ℤ} {ℓ : Fin k → ℤ} {Z : Zones k n}
  {X Y V : Rect K k n}
variable {a : Stage K n} {w v : Fin k → Stage K n} {o : Output K k n}

def patch (v : Fin n → K) (r : K) (x : Fin n → K) :
    List (Fin n) → Result (Fin n → K)
  | [] => ⟨x,1+1⟩
  | j::xs =>
    let t := patch v r x xs
    let y := t.value j-r*v j
    ⟨Function.update t.value j y,1+1+1+t.cost+2+2+1+1+1+2⟩

theorem patch_cell (v : Fin n → K) (r : K) (x : Fin n → K) (xs : List (Fin n))
    (d : xs.Nodup) (i : Fin n) :
    (patch v r x xs).value i = if i ∈ xs then x i-r*v i else x i := by
  induction xs with
  | nil => simp [patch]
  | cons j xs ih =>
    obtain ⟨u,w⟩ := List.nodup_cons.mp d
    by_cases e : i = j
    · subst i
      simp [patch,ih w,u]
    · simp [patch,e,ih w]

theorem patch_cost (v : Fin n → K) (r : K) (x : Fin n → K) (xs : List (Fin n)) :
    (patch v r x xs).cost = 2+12*xs.length := by
  induction xs with
  | nil => rfl
  | cons j xs ih => simp only [patch,ih,List.length_cons]; omega

theorem patch_eq (h : a.Valid) (s : Scoped a) (x : Fin n → K) :
    (patch a.rho (x a.hub) x a.members).value = a.act x := by
  ext i
  simp only [patch_cell _ _ _ _ h.nodup,h.members,Stage.act,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  split
  · rfl
  · rename_i t
    have e : a.rho i = 0 := by by_contra y; exact t (s.2 i y)
    rw [e,mul_zero,sub_zero]

variable [DecidableEq K]

def localRun (a : Stage K n) (x : Fin n → K) : Result (Fin n → K) :=
  if x a.hub = 0 then ⟨x,1+2+1+1+1⟩
  else
    let p := patch a.rho (x a.hub) x a.members
    ⟨p.value,1+2+1+1+1+1+1+1+p.cost⟩

def work (w : Fin k → Stage K n) (Z : Zones k n) (i j : Fin k) :=
  if Z j (w i).hub then (mask (Z i)).card else 0

theorem local_spec (h : (w s).Valid) (v : Scoped (w s)) (z : (w s).scope = Z s)
    (b : Within (Z t) x) :
    (localRun (w s) x).value = (w s).act x ∧
    (localRun (w s) x).cost ≤ 12+12*work w Z s t := by
  rw [localRun]
  split
  · rename_i e
    exact ⟨by simp [Stage.act,e],by dsimp; omega⟩
  · rename_i e
    refine ⟨patch_eq h v x,?_⟩
    simp only [work,b _ e,if_true,patch_cost,h.size,z]
    omega

end
end FastLDMI.Adapt
