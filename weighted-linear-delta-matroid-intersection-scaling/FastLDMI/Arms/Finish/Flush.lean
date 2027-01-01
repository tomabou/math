import FastLDMI.Arms.Finish.Valid
open LDMI Finset
open scoped symmDiff

namespace FastLDMI.Arms.Finish
open Dag Scalar Blocking MM
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {A B Z : LDMI.Mat V K} {s t u N : Finset V} {x y i j : V}
    {b k G m n r : ℕ} {l q : List V} {d : Axis V}
    {g : MM.Kernels} {ε S T C D : ℝ}

/-! # Refresh at a full batch

The patch stack is a counted list. Its cached length is initialized to
zero by `Pack.start`, read for each threshold test, and incremented once
in `Pack.push`. The comparison never traverses the list. The variable
`f` in the proofs counts refreshes and is not stored by the algorithm.
-/

variable {P Q : Pack V K}


def refresh (C D ε : ℝ) (n b : ℕ) : ℝ :=
  Blocking.AxisPivot.rate C D ε * MM.Schur.first (n+1) (2*b) ε

namespace Pack

def flush (d : Axis V) (g : Kernels) (b : ℕ) (P : Pack V K) : Result (Pack V K) :=
  if P.count < b then
    ⟨P,steps [.read,.read,.jump,.read,.write]⟩
  else
    let m := Blocking.AxisPivot.run g d P.base P.mask
    let q := start d m.value.2
    ⟨q.value,m.cost+q.cost+steps [.read,.read,.jump,.read,.read,.read,.read,.read,
      .jump,.read,.read,.read,.jump,.read,.write]⟩

def advance (d : Axis V) (g : Kernels) (b : ℕ) (P : Pack V K) (x y : V) : Result (Pack V K) :=
  let t := P.push d x y
  let w := t.value.flush d g b
  ⟨w.value,t.cost+w.cost+steps [.read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump,.write]⟩

theorem refresh_le (h : MM.Realizes g ε S T C D) (d : Axis V)
    (r : Good P N) (z : P.patches.length = b) :
    let m := Blocking.AxisPivot.run g d P.base P.mask
    m.value.2 = P.current ∧ (m.cost : ℝ) ≤ refresh C D ε d.len b := by
  obtain ⟨o,t⟩ := Blocking.AxisPivot.run_spec h d P.base P.mask
  refine ⟨unique r.base r.now r.pivot (o.swap (o.regular.mpr r.regular)), t.trans ?_⟩
  rw [refresh,r.size,z]
  exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Blocking.AxisPivot.rate_pos h).le

theorem flush_ok (h : MM.Realizes g ε S T C D) (d : Axis V)
    (r : Good P N) (a : 0 < b) (c : P.patches.length ≤ b) :
    let t := P.flush d g b
    Ready t.value N b ∧ t.value.current = P.current ∧
    ∃ f : ℕ, f*b+t.value.patches.length = P.patches.length ∧
      (t.cost : ℝ) ≤ ((40*(d.len+1) : ℕ):ℝ) + f*refresh C D ε d.len b := by
  simp only [flush,r.count]
  split
  next v =>
    exact ⟨⟨r,v⟩,rfl,0,by simp,by simp [steps];linarith⟩
  next v =>
    have e := Nat.le_antisymm c (le_of_not_gt v)
    obtain ⟨o,p⟩ := refresh_le h d r e
    obtain ⟨j,k⟩ := start_ok d (Blocking.AxisPivot.run g d P.base P.mask).value.2
    rw [o] at j k
    simp only [o,j]
    refine ⟨initial r.now _ a,rfl,1,by simp [plain,e],?_⟩
    have l : ((start d P.current).cost : ℝ) ≤ ((18+8*d.len:ℕ):ℝ) := by exact_mod_cast k
    simp only [steps,List.length_cons,List.length_nil]
    push_cast at l ⊢
    linarith

theorem advance_ok (h : MM.Realizes g ε S T C D) (d : Axis V)
    (u : Ready P (insert x s) b) (z : y ∈ s) (v : x ∉ s)
    (e : Edge P.current x y) :
    let t := P.advance d g b x y
    Ready t.value (s.erase y) b ∧ t.value.current = LDMI.pivot P.current x y ∧
    ∃ f : ℕ, f*b+t.value.patches.length = P.patches.length+1 ∧
      (t.cost : ℝ) ≤ ((300*(d.len+1)*b : ℕ):ℝ) + f*refresh C D ε d.len b := by
  have a : 0 < b := Nat.zero_lt_of_lt u.short
  have s₁ : (P.push d x y).value.patches.length = P.patches.length+1 := rfl
  obtain ⟨w,j,f,k,t⟩ := flush_ok h d (u.toGood.push d z v e) a
    (by rw [s₁]; exact u.short)
  refine ⟨w,j.trans (current_push d _ x y),f,k.trans s₁,?_⟩
  have m : (((P.push d x y).cost + 40*(d.len+1) + 11 : ℕ):ℝ) ≤
      ((300*(d.len+1)*b : ℕ):ℝ) := by
    exact_mod_cast (show (P.push d x y).cost + 40*(d.len+1) + 11 ≤ 300*(d.len+1)*b from by
      nlinarith [push_cost d P x y u.short,Nat.mul_le_mul_left d.len a])
  simp only [advance,steps,List.length_cons,List.length_nil]
  push_cast at m t ⊢
  linarith

end Pack

end
end FastLDMI.Arms.Finish
