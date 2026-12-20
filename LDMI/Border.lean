import LDMI.Expand
import Mathlib.Tactic.FieldSimp

/-! Add two indices to an alternating matrix by specifying two rows.
The same implementation is used in wrapping and in the split operation. -/

namespace LDMI
variable {V K : Type*} [DecidableEq V] [Field K] {A : Mat V K}
  {b t i j : V} {u v : V → K} {c : K}

def border (A : Mat V K) (b t : V) (u v : V → K) (c : K) : Mat V K := fun i j =>
  if i = j then 0 else if i = b then (if j = t then c else u j) else
  if i = t then (if j = b then -c else v j) else
  if j = b then -u i else if j = t then -v i else A i j

theorem Alt.border (a : Alt A) (ne : b ≠ t) (u v : V → K) (c : K) :
    Alt (LDMI.border A b t u v c) where
  diag i := if_pos rfl
  skew i j := by
    by_cases e : i = j
    · subst j; simp [LDMI.border]
    by_cases h : i = b
    · subst i
      by_cases g : j = t <;> simp_all [LDMI.border,Ne.symm]
    by_cases g : i = t
    · subst i
      by_cases m : j = b <;> simp_all [LDMI.border,Ne.symm]
    by_cases k : j = b
    · subst j; simp [LDMI.border,h,g,Ne.symm e]
    by_cases m : j = t
    · subst j; simp [LDMI.border,h,g,ne.symm,Ne.symm e]
    simp [LDMI.border,h,g,k,m,e,Ne.symm e,a.skew i j]

theorem border_bt (ne : b ≠ t) : border A b t u v c b t = c := by
  simp [border,ne]

theorem border_b (hi : i ≠ b) (ht : i ≠ t) : border A b t u v c b i = u i := by
  simp [border,hi.symm,ht]

theorem border_t (ne : b ≠ t) (hi : i ≠ b) (ht : i ≠ t) : border A b t u v c t i = v i := by
  simp [border,ne.symm,hi,ht.symm]

theorem border_old (a : Alt A) (ib : i ≠ b) (it : i ≠ t) (jb : j ≠ b) (jt : j ≠ t) :
    border A b t u v c i j = A i j := by
  by_cases e : i = j
  · subst j; simp [border,a.diag]
  · simp [border,e,ib,it,jb,jt]

theorem pivot_bt (a : Alt A) (e : Edge A b t) :
    pivot A b t b t = -(A b t)⁻¹ := by
  have h := a.ne e
  unfold Edge at e
  simp only [pivot,col,basis,a.diag,a.skew t b,ite_true,if_neg h, if_neg h.symm]
  field_simp
  ring

theorem pivot_b (a : Alt A) (e : Edge A b t) (ib : i ≠ b) (it : i ≠ t) :
    pivot A b t b i = A t i / A b t := by
  have h := a.ne e
  unfold Edge at e
  simp only [pivot,col,basis,a.diag,a.skew i t,ite_true,if_neg h,if_neg ib,if_neg it,
    a.skew i b]
  field_simp
  ring

theorem pivot_t (a : Alt A) (e : Edge A b t) (ib : i ≠ b) (it : i ≠ t) :
    pivot A b t t i = -A b i / A b t := by
  have h := a.ne e
  unfold Edge at e
  simp only [pivot,col,basis,a.diag,a.skew t b,a.skew i t,ite_true,if_neg h.symm,if_neg ib,
    if_neg it,a.skew i b]
  field_simp
  ring

theorem pivot_old (a : Alt A) (ib : i ≠ b) (it : i ≠ t) (jb : j ≠ b) (jt : j ≠ t) :
    pivot A b t i j = A i j + (A t i * A b j - A b i * A t j) / A b t := by
  simp only [pivot,col,basis,if_neg ib,if_neg it,if_neg jb,if_neg jt,
    a.skew i b,a.skew i t,a.skew j b,a.skew j t]
  ring

end LDMI
