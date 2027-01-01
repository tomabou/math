import FastLDMI.Ports.Basis

/-!
# Choosing a new hub

The substituted row contains its pivot with coefficient one. A leading
row retains exactly the coordinates of equal price.
-/
open Matrix Finset Sum LDMI
open scoped Matrix
namespace FastLDMI.Polar
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {q : V → ℤ} {h : V} {f r : V → K} {x : H V → K}

def fan (h : V) (f : V → K) : Matrix V V K := (1 : Matrix V V K).updateRow h f

def exactRow (q : V → ℤ) (h : V) (f : V → K) (j : V) :=
  if q h = q j then f j else 0

structure Ready (q : V → ℤ) (h : V) (f : V → K) : Prop where
  unit : f h = 1
  downward : ∀ i, f i ≠ 0 → q h ≤ q i

theorem fan_mv (h : V) (f z : V → K) (i : V) :
    (fan h f *ᵥ z) i = if i = h then f ⬝ᵥ z else z i := by
  by_cases e : i = h
  · subst i; rw [mulVec,fan,updateRow_self,if_pos rfl]
  · rw [if_neg e,mulVec,fan,updateRow_ne e]
    exact congrFun (one_mulVec z) i

theorem fan_row (h : V) (f : V → K) :
    (fan h f)ᵀ *ᵥ Star.unitVec K h = f := by
  rw [Star.unitVec,mulVec_single_one]; exact updateRow_self ..

theorem fan_unit (n : f h = 1) : IsUnit (fan h f).det := by
  rw [unit_iff]
  intro z e
  have g (i : V) (y : i ≠ h) : z i = 0 := by
    simpa [fan_mv,y] using congrFun e i
  have t := congrFun e h
  rw [fan_mv,if_pos rfl,dotProduct,sum_eq_single h] at t
  · rw [n,one_mul] at t
    exact funext fun i => by by_cases a : i = h; subst i; exact t; exact g i a
  · exact fun i _ y => by rw [g _ y,mul_zero]
  · simp

omit [Fintype V] in
theorem Ready.exact (a : Ready q h f) : Ready q h (exactRow q h f) := by
  exact ⟨by simp [exactRow,a.unit],fun j e => a.downward j (by
    by_contra z; exact e (by simp [exactRow,z]))⟩

theorem Ready.compatible (a : Ready q h f) : Compatible q q (fan h f) := by
  refine ⟨fan_unit a.unit,?_,rfl⟩
  intro i j e
  by_cases k : i = h
  · subst i; rw [fan,updateRow_self] at e
    exact a.downward _ e
  rw [fan,updateRow_ne k] at e
  exact Respects.one q e

omit [Fintype V] in
theorem lead_fan (q : V → ℤ) (h : V) (f : V → K) :
    lead q q (fan h f) = fan h (exactRow q h f) := by
  ext i j
  by_cases k : i = h
  · subst i; simp [lead_apply,fan,exactRow]
  rw [lead_apply,fan,fan,updateRow_ne k,updateRow_ne k]
  exact congrArg (fun M : Matrix V V K => M i j) (lead_one q)

theorem fan_mom (n : f h = 1) (a : K) :
    ((fan h f)⁻¹)ᵀ *ᵥ (a • f) = a • Star.unitVec K h := by
  rw [mulVec_smul]
  congr 1
  calc
    _ = ((fan h f)⁻¹)ᵀ *ᵥ ((fan h f)ᵀ *ᵥ Star.unitVec K h) := by rw [fan_row]
    _ = _ := by rw [mulVec_mulVec,← transpose_mul,mul_nonsing_inv _ (fan_unit n),
      transpose_one,one_mulVec]

omit [Field K] in
theorem X_away (h : V) (x : H V → K) (i : V) (d : i ≠ h) : X h x i = pos x i := by
  simp [X,flat,top,spot,d,pos]

omit [Field K] in
theorem X_here (h : V) (x : H V → K) : X h x h = mom x h := by
  simp [X,flat,top,spot,mom]

theorem Y_zero_iff (h : V) (x : H V → K) :
    Y h x = 0 ↔ pos x h = 0 ∧ ∃ a : K, mom x = a • Star.unitVec K h := by
  constructor
  · intro e
    refine ⟨by simpa [pos,Y,flat,bot,spot,other] using congrFun e h, mom x h,?_⟩
    ext i
    by_cases n : i = h
    · subst i; simp [Star.unitVec]
    · simpa [mom,Y,flat,bot,spot,other,n,Ne.symm n,Star.delta] using congrFun e i
  · rintro ⟨u,a,w⟩
    ext i
    by_cases n : i = h
    · subst i; simpa [pos,Y,flat,bot,spot,other] using u
    · simpa [mom,Y,flat,bot,spot,other,n,Ne.symm n,Star.delta] using congrFun w i

theorem fan_Y (n : f h = 1) :
    Y h (basis (fan h f) *ᵥ x) = 0 ↔ f ⬝ᵥ pos x = 0 ∧ ∃ a : K, mom x = a • f := by
  rw [Y_zero_iff,basis_mv]
  change (fan h f *ᵥ pos x) h = 0 ∧
    (∃ a : K, ((fan h f)⁻¹)ᵀ *ᵥ mom x = a • Star.unitVec K h) ↔ _
  rw [fan_mv,if_pos rfl]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨a,g⟩
    have z := congrArg ((fan h f)ᵀ *ᵥ ·) g
    dsimp only at z
    rw [mulVec_mulVec,← transpose_mul,nonsing_inv_mul _ (fan_unit n),
      transpose_one,one_mulVec,mulVec_smul,fan_row] at z
    exact ⟨a,z⟩
  · rintro ⟨a,g⟩
    exact ⟨a,by rw [g,fan_mom n]⟩

theorem fan_X (d : r h = 0) (f : V → K) (x : H V → K) :
    r ⬝ᵥ X h (basis (fan h f) *ᵥ x) = r ⬝ᵥ pos x := by
  refine sum_congr rfl fun j _ => ?_
  by_cases a : j = h
  · subst j; rw [d,zero_mul,zero_mul]
  rw [X_away _ _ _ a,basis_mv]
  change r j * (fan h f *ᵥ pos x) j = _
  rw [fan_mv,if_neg a]

end FastLDMI.Polar
