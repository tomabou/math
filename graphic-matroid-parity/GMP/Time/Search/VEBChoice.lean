import GMP.Time.Search.VEBAsk

/-!
# Reading one branch and reconstructing one pair of digits
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

variable {a : Array ℕ} {s : Sparse} {h p x : ℕ}

theorem there_yes {p x : ℕ} (w : 0 < s.value p ∧ s.value p ≤ x) :
    there (s,p,x) = (true,30) := by
  simp [there,Sparse.probe_eq,Cost.bind,Cost.lt,Cost.le,Cost.conj,w.1,w.2]

theorem there_no {p x : ℕ} (w : ¬(0 < s.value p ∧ s.value p ≤ x)) :
    there (s,p,x) = (false,30) := by
  by_cases h : 0 < s.value p
  · have ne : ¬ s.value p ≤ x := fun u => w ⟨h,u⟩
    simp [there,Sparse.probe_eq,Cost.bind,Cost.lt,Cost.le,Cost.conj,h,ne]
  simp [there,Sparse.probe_eq,Cost.bind,Cost.lt,Cost.le,Cost.conj,h]

theorem local_eq (pw : Powers a h) (nz : p ≠ 0)
    (yes : there (s,sector p (radix h) (x/radix h+1),x%radix h+1) = (true,30)) :
    down ((a,s),h+1,p,x) = (((1,radix h,x/radix h),(a,s),h,
      sector p (radix h) (x/radix h+1),x%radix h),53) := by
  simp [down,Cost.eq,nz,branch,choose,Cost.bind,Cost.sub,Cost.read,
    pw h le_rfl,Cost.div,Cost.mod,child_eq,Cost.add,yes,ret]

theorem earlier_eq (pw : Powers a h) (nz : p ≠ 0)
    (no : there (s,sector p (radix h) (x/radix h+1),x%radix h+1) = (false,30))
    (yes : there (s,sector p (radix h) 0,x/radix h) = (true,30)) :
    down ((a,s),h+1,p,x) = (((2,radix h,p),(a,s),h,sector p (radix h) 0,x/radix h-1),88) := by
  have k : sector p (radix h) 0 = p+2 := by simp [sector]
  rw [k] at yes ⊢
  simp [down,Cost.eq,nz,branch,choose,Cost.bind,Cost.sub,Cost.read,
    pw h le_rfl,Cost.div,Cost.mod,child_eq,Cost.add,no,yes,ret]

theorem least_at (pw : Powers a h) (nz : p ≠ 0)
    (no : there (s,sector p (radix h) (x/radix h+1),x%radix h+1) = (false,30))
    (before : there (s,sector p (radix h) 0,x/radix h) = (false,30)) :
    down ((a,s),h+1,p,x) = (((0,s.value p-1,0),(a,s),0,0,0),113) := by
  have k : sector p (radix h) 0 = p+2 := by simp [sector]
  rw [k] at before
  simp [down,Cost.eq,nz,branch,choose,Cost.bind,Cost.sub,Cost.read,
    pw h le_rfl,Cost.div,Cost.mod,child_eq,Cost.add,no,before,ret,Sparse.probe_eq]

theorem return_old (r : Register) (v x : ℕ) :
    raiseDigit ((0,v,0),r,x) = ((r,v),2) := rfl

theorem return_local (r : Register) (b i x : ℕ) :
    raiseDigit ((1,b,i),r,x) = ((r,b*i+x),8) := rfl

theorem return_earlier (r : Register) (b p x : ℕ) :
    raiseDigit ((2,b,p),r,x) = ((r,b*x+(r.2.value (sector p b (x+1)+1)-1)),47) := rfl

theorem core_step (z : Job) (h : ℕ) :
    predCore (h+1) z =
      let w := down z
      let r := predCore h w.1.2
      let u := raiseDigit (w.1.1,r.1)
      (u.1,w.2+(r.2+u.2+1)+1) := by
  rw [predCore,StackLoop.denote]
  rfl

end GMP.Search.VEB

