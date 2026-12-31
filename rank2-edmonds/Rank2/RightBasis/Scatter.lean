import Rank2.RightBasis.Pack

/-! Decode a mask by clearing one array and marking the selected
original positions once each. No scan of a pair of sets is needed. -/
set_option autoImplicit false
namespace Rank2.RightBasis
open Run
variable {m d : ℕ} {u : Book m}

def mark (t : Support d) (e : Fin m) (j : ℕ) (v : Vector Bool m) : Run (Vector Bool m) :=
  if hj : j < d then
    if t ⟨j,hj⟩ then .step (v.set e.val true e.isLt) 13
    else .step v 11
  else .step v 8

def decoded (u : Book m) (t : Support d) :
    (k : ℕ) → k ≤ u.count → Run (Vector Bool m)
  | 0, _ => collect fun _ => Run.step false 1
  | k+1, h => (decoded u t k (Nat.le_of_succ_le h)).bind (mark t (u.pick ⟨k,h⟩) k)

def scatter (u : Book m) (t : Support d) : Run (Support m) :=
  (decoded u t u.count le_rfl).bind fun v => .pure v.get

theorem mark_ok (t : Support d) (j : Fin d) (e : Fin m) (v : Vector Bool m) :
    let r := mark t e j.val v
    r.work ≤ 13 ∧ r.peak = 0 ∧
    ∀ i, r.val.get i = true ↔ v.get i = true ∨ (e = i ∧ t j = true) := by
  simp only [mark,dite_eq_left j.isLt,Fin.eta]
  cases ht : t j
  · simp [Run.step]
  refine ⟨le_rfl,rfl,fun i => ?_⟩
  by_cases he : e = i
  · subst i
    have h : (v.set e.val true e.isLt).get e = true := Vector.getElem_set_self e.isLt
    simp [Run.step,h]
  · have h : (v.set e.val true e.isLt).get i = v.get i :=
      Vector.getElem_set_ne e.isLt i.isLt (fun h => he (Fin.ext h))
    simp [Run.step,h,he]

theorem decoded_ok (t : Support d) (hu : u.count ≤ d) (k : ℕ) (hk : k ≤ u.count) :
    let r := decoded u t k hk
    r.work ≤ 2+m*6+k*13 ∧ r.peak = 0 ∧
    ∀ i, r.val.get i = true ↔ ∃ j, j.val < k ∧ u.pick j = i ∧ t (Fin.castLE hu j) = true := by
  induction k with
  | zero =>
    have h := collected (v := fun _ : Fin m => false)
      (f := fun _ => Run.step false 1) (w := 1) (b := 0) (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
    refine ⟨h.2.1.trans (by omega),Nat.eq_zero_of_le_zero h.2.2,fun i => ?_⟩
    rw [decoded,h.1,ofFn_at]
    simp
  | succ k ih =>
    let j : Fin u.count := ⟨k,hk⟩
    let r := decoded u t k (Nat.le_of_succ_le hk)
    obtain ⟨hw,hp,hv⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨hw',hp',hv'⟩ := mark_ok t (Fin.castLE hu j) (u.pick j) r.val
    rw [decoded]
    refine ⟨(Nat.add_le_add hw hw').trans (by omega),?_,fun i => ?_⟩
    · exact (max_le (le_of_eq hp) (le_of_eq hp')).antisymm (Nat.zero_le _)
    · refine (hv' i).trans ?_
      constructor
      · rintro (hl|hl)
        · obtain ⟨l,hlt,he,ht⟩ := (hv i).mp hl
          exact ⟨l,Nat.lt_succ_of_lt hlt,he,ht⟩
        · exact ⟨j,Nat.lt_succ_self _,hl⟩
      · rintro ⟨l,hl,he,ht⟩
        rcases (Nat.le_of_lt_succ hl).eq_or_lt with hs|hs
        · have hj : l = j := Fin.ext hs
          exact .inr (hj ▸ (show u.pick l = i ∧ t (Fin.castLE hu l) = true from ⟨he,ht⟩))
        · exact .inl ((hv i).mpr ⟨l,hs,he,ht⟩)

theorem scatter_ok (t : Support d) (hu : u.count ≤ d) :
    let r := scatter u t
    r.work ≤ 2+m*6+d*13 ∧ r.peak = 0 ∧ Lift u.pick (t ∘ Fin.castLE hu) r.val := by
  obtain ⟨hw,hp,hv⟩ := decoded_ok t hu u.count le_rfl
  simp only [scatter,Run.bind,Run.pure,add_zero,max_eq_left (Nat.zero_le _)]
  refine ⟨hw.trans (by omega),hp,fun i => ?_⟩
  simpa [Lift] using hv i

end Rank2.RightBasis
