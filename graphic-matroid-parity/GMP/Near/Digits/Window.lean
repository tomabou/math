import GMP.Near.Digits.Ancestor

/-!
# Two boundary intervals per digit scale

Take the portion of the depth interval covered by complete aligned
steps of size p. Discarding the complete steps of size p·D leaves
at most two intervals, each of length at most p·D.
-/

namespace GMP.Near.Digits

open GMP.Near.Sample

def ceil (n p : ℕ) := (n+p-1)/p*p
def floor (n p : ℕ) := n/p*p

def window (L R p D : ℕ) (right : Bool) : Token :=
  let a := ceil L p
  let b := floor R p
  let c := ceil L (p*D)
  let d := floor R (p*D)
  if right then (if a ≤ d then d else a,b) else (a,if c ≤ d then c else d)

def covers (w : Token) (h : ℕ) := w.1 < h ∧ h ≤ w.2

variable {L R h p D : ℕ}

theorem round_down (n : ℕ) (pos : 0 < p) :
    floor n p ≤ n ∧ n < floor n p + p ∧ p ∣ floor n p := by
  have eq := Nat.div_add_mod n p
  have lt := Nat.mod_lt n pos
  rw [Nat.mul_comm p] at eq
  unfold floor
  exact ⟨by omega,by omega,dvd_mul_left ..⟩

theorem round_up (n : ℕ) (pos : 0 < p) :
    n ≤ ceil n p ∧ ceil n p < n+p ∧ p ∣ ceil n p := by
  obtain ⟨low,up,dvd⟩ := round_down (n+p-1) pos
  change n ≤ floor (n+p-1) p ∧ floor (n+p-1) p < n+p ∧ _
  exact ⟨by omega,by omega,dvd⟩

theorem windows (L R : ℕ) (pos : 0 < p) (base : 0 < D) (s : Bool) :
    let w := window L R p D s
    L ≤ w.1 ∧ w.2 ≤ R ∧ p ∣ w.1 ∧ p ∣ w.2 ∧ w.2-w.1 ≤ D*p := by
  obtain ⟨lo,_,a⟩ := round_up L pos
  obtain ⟨hi,_,b⟩ := round_down R pos
  obtain ⟨_,up,c⟩ := round_up L (Nat.mul_pos pos base)
  obtain ⟨stop,lower,d⟩ := round_down R (Nat.mul_pos pos base)
  have c' := dvd_trans (dvd_mul_right p D) c
  have d' := dvd_trans (dvd_mul_right p D) d
  rw [Nat.mul_comm D p]
  cases s
  · simp only [window,Bool.false_eq_true,ite_false]
    split
    · exact ⟨lo,by omega,a,c',by omega⟩
    exact ⟨lo,stop,a,d',by omega⟩
  simp only [window,ite_true]
  split
  · exact ⟨by omega,hi,d',b,by omega⟩
  exact ⟨lo,hi,a,b,by omega⟩

theorem next_level (inward : ceil L p < h ∧ h ≤ floor R p)
    (skip : ∀ s, ¬covers (window L R p D s) h) :
    ceil L (p*D) < h ∧ h ≤ floor R (p*D) := by
  have left := skip false
  have right := skip true
  simp only [covers,window,Bool.false_eq_true,ite_false,ite_true] at left right
  split at left <;> split at right <;> omega

theorem choose (base : 2 ≤ D) (max : R ≤ D^36) (inward : L < h ∧ h ≤ R) :
    ∃ k ≤ 36, ∃ b, covers (window L R (D^k) D b) h := by
  by_contra! none
  have every (k) (hk : k ≤ 37) : ceil L (D^k) < h ∧ h ≤ floor R (D^k) := by
    induction k with
    | zero => simpa [ceil,floor] using inward
    | succ k ih =>
      rw [pow_succ]
      exact next_level (ih (Nat.le_of_succ_le hk)) (none _ (by omega))
  have last := (every 37 le_rfl).2
  have le := max.trans_lt (Nat.pow_lt_pow_right base (show 36 < 37 from by decide))
  rw [floor,Nat.div_eq_of_lt le,Nat.zero_mul] at last
  omega

theorem width (pos : 0 < p) (base : 0 < D) (L R : ℕ) (b : Bool) :
    let w := window L R p D b
    (w.2-w.1)/p*p = w.2-w.1 ∧ (w.2-w.1)/p ≤ D := by
  obtain ⟨_,_,lo,hi,le⟩ := windows L R pos base b
  have eq := Nat.div_mul_cancel (Nat.dvd_sub hi lo)
  exact ⟨eq,le_of_not_gt (fun gt =>
    (Nat.mul_lt_mul_of_pos_right gt pos).not_ge (eq.trans_le le))⟩

end GMP.Near.Digits
