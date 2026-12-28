import GMP.Outer.Powers

/-! # Checked early-stopping bisection on a monotone scalar test -/

namespace GMP.Outer

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Interval := ℕ × ℕ

def half (f : Flag) (_ : ℕ) (w : Interval) : Run (Interval × Bool) :=
  Cost.bind (Cost.add w.1 w.2) fun sum =>
  Cost.bind (Cost.div sum 2) fun mid =>
  branch (Cost.eq mid w.1)
    (fun _ => ret (w,true))
    (fun _ => branch (f mid)
      (fun _ => ret ((mid,w.2),false))
      (fun _ => ret ((w.1,mid),false)))

def bisect (n : ℕ) (f : Flag) :=
  Cost.bind (Cost.add n 1) fun top =>
  Cost.bind (repeatUntil top (half f) (0,top)) fun w =>
  ret w.1

variable {n lo hi target c : ℕ} {f : Flag}

theorem half_end (f : Flag) (i lo hi : ℕ) (eq : (lo+hi)/2 = lo) :
    half f i (lo,hi) = (((lo,hi),true),6) := by
  simp [half,Cost.bind,Cost.add,Cost.div,branch,Cost.eq,eq,ret]

theorem half_yes (f : Flag) (i lo hi : ℕ) (ne : (lo+hi)/2 ≠ lo)
    (yes : (f ((lo+hi)/2)).1 = true) :
    half f i (lo,hi) = ((((lo+hi)/2,hi),false),(f ((lo+hi)/2)).2+7) := by
  simp [half,Cost.bind,Cost.add,Cost.div,branch,Cost.eq,ne,yes,ret]
  omega

theorem half_no (f : Flag) (i lo hi : ℕ) (ne : (lo+hi)/2 ≠ lo)
    (no : ¬(f ((lo+hi)/2)).1 = true) :
    half f i (lo,hi) = (((lo,(lo+hi)/2),false),(f ((lo+hi)/2)).2+7) := by
  simp [half,Cost.bind,Cost.add,Cost.div,branch,Cost.eq,ne,no,ret]
  omega

theorem bisect_from
    (ok : ∀ x, (f x).1 = true ↔ x ≤ target)
    (price : ∀ x, (f x).2 ≤ c)
    (fuel i r : ℕ) (hl : lo ≤ target) (hh : target < hi)
    (steps : hi ≤ lo + fuel) (width : hi ≤ lo + 2^r) :
    let z := untilFrom (half f) fuel i (lo,hi)
    z.1.1 = target ∧ z.2 ≤ 8+r*(c+10) := by
  induction fuel generalizing i lo hi r with
  | zero => omega
  | succ fuel ih =>
    rw [untilFrom]
    by_cases eq : (lo+hi)/2 = lo
    · rw [half_end _ _ _ _ eq]
      simp only [ite_true]
      exact ⟨by omega,by omega⟩
    cases r with
    | zero => rw [pow_zero] at width; omega
    | succ r =>
      rw [pow_succ] at width
      have cost := price ((lo+hi)/2)
      by_cases hit : (f ((lo+hi)/2)).1 = true
      · obtain ⟨out,time⟩ := ih (i+1) r ((ok _).mp hit) hh (by omega) (by omega)
        rw [half_yes _ _ _ _ eq hit]
        simp only [Bool.false_eq_true,ite_false,Nat.succ_mul]
        exact ⟨out,by omega⟩
      obtain ⟨out,time⟩ := ih (i+1) r hl (lt_of_not_ge (mt (ok _).mpr hit))
        (by omega) (by omega)
      rw [half_no _ _ _ _ eq hit]
      simp only [Bool.false_eq_true,ite_false,Nat.succ_mul]
      exact ⟨out,by omega⟩

theorem bisect_spec (max : target ≤ n)
    (ok : ∀ x, (f x).1 = true ↔ x ≤ target)
    (price : ∀ x, (f x).2 ≤ c) :
    (bisect n f).1 = target ∧ (bisect n f).2 ≤ 11 + Nat.clog 2 (n+1)*(c+10) := by
  obtain ⟨out,time⟩ := bisect_from ok price (n+1) 0 (Nat.clog 2 (n+1))
    (Nat.zero_le _) (show target < n+1 by omega) (by omega)
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) (n+1))
  simp only [bisect,Cost.bind,Cost.add,ret,repeatUntil]
  exact ⟨out,by omega⟩

section Syntax

variable {F E : Type} [Field F] [DecidableEq F]

theorem exposeFlag {S X : Type} {e : X → E} {p : X → Run (S × Bool)}
    (h : Checked F (fun z => keep (e z) (p z))) :
    Checked F (fun z => Greedy.carried (e z) (p z)) :=
  Checked.output h .unassoc

/-- The flag is exposed to the loop while retaining the environment. -/
theorem checkedHalf {f : E → Flag} (hf : ReadFlag F f) :
    Checked F (fun z : ℕ × E × Interval =>
      Greedy.carried z.2.1 (half (f z.2.1) z.1 z.2.2)) := by
  apply exposeFlag
  unfold half
  apply letKeep
  · exact .idx .add (.fst (.snd (.snd .arg))) (.snd (.snd (.snd .arg)))
  apply letKeep
  · exact .idx .div (.snd .arg) (.lit .index 2)
  apply branchKeep
  · certify_cost
  · exact .value (by certify_cost)
  apply branchKeep
  · exact .input (.pair (.fst (.snd (.fst (.fst .arg)))) (.snd .arg)) hf
  · exact .value (by certify_cost)
  exact .value (by certify_cost)

theorem checkedBisect {n : E → ℕ} {f : E → Flag} (hn : View F n) (hf : ReadFlag F f) :
    Checked F (fun z => keep z (bisect (n z) (f z))) := by
  unfold bisect
  apply letKeep
  · exact .idx .add hn (.lit .index 1)
  have sweep := Greedy.checkedUntil (bound := fun z : E × ℕ => z.2)
    (body := fun i (z : E × ℕ) => half (f z.1) i) (.snd .arg)
    (checkedHalf (hf.focus (.fst .arg)))
  have m : Move F (fun z : E × ℕ => (z,(0,z.2))) :=
    .save (.pair .index .index) (.pair (.lit .index 0) (.snd .arg))
  exact Checked.input m (Checked.pipe sweep (.value (.split .fst .fst)))

end Syntax
end GMP.Outer
