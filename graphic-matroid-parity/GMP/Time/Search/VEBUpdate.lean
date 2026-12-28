import GMP.Time.Search.VEBInsert

/-!
# Exact transition costs for the insertion loop
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

def Powers (r : Array ℕ) (h : ℕ) := ∀ i ≤ h, r[i]? = some (radix i)

variable {a : Array ℕ} {s : Sparse} {h p x : ℕ}

theorem Powers.previous (r : Powers a (h+1)) : Powers a h :=
  fun i hi => r i (Nat.le_succ_of_le hi)

theorem ready_eq (l x : ℕ) : ready (l,x) = (decide (l = 0 ∨ l = x+1),7) := by
  by_cases z : l = 0 <;> by_cases e : l = x+1 <;>
    simp [ready,Cost.bind,Cost.add,Cost.eq,Cost.disj,z,e]

theorem work_zero (a : Array ℕ) (nz : p ≠ 0) (hp : p+1 < s.size) (x : ℕ) :
    work 0 ((a,s),0,p,x) = ((a,(rise (s,p,x)).1),143) := by
  have e := (rise_spec s p x hp).2.2
  simp [work,Cost.bind,Cost.loop,Cost.loopFrom,finalize,branch,Cost.eq,nz,Cost.frame,e]

theorem work_next (z : Job) (h : ℕ) :
    work (h+1) z =
      let a := updateStep z
      let b := work h a.1
      (b.1,a.2+2+b.2) := by
  unfold work
  rw [StackLoop.loop_head]
  simp only [Cost.bind,Prod.mk.injEq,true_and]
  omega

theorem work_finished (a : Register) (h : ℕ) :
    work h (a,0,0,0) = (a,4+4*h) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have e : updateStep (a,0,0,0) = ((a,0,0,0),2) := rfl
    rw [work_next]
    simp only [e,ih,Prod.mk.injEq,true_and]
    omega

theorem stop_eq (a : Array ℕ) (h : ℕ) (nz : p ≠ 0) (hp : p+1 < s.size)
    (z : s.value p = 0 ∨ s.value p = x+1) :
    updateStep ((a,s),h+1,p,x) = (((a,(rise (s,p,x)).1),0,0,0),177) := by
  have e := (rise_spec s p x hp).2.2
  simp [updateStep,takeStep,Cost.eq,nz,branch,Cost.bind,Cost.sub,Sparse.probe_eq,
    Cost.frame,ready_eq,z,e,ret]

theorem active_eq (a : Array ℕ) (h : ℕ) (nz : p ≠ 0) (hp : p+1 < s.size)
    (l : s.value p ≠ 0) (ne : s.value p ≠ x+1) :
    let z := descend ((a,(rise (s,p,x)).1),h,p,forwarded (s.value p) x)
    updateStep ((a,s),h+1,p,x) = (z.1,182+z.2) := by
  have e := (rise_spec s p x hp).2.2
  simp [updateStep,takeStep,Cost.eq,nz,branch,Cost.bind,Cost.sub,Sparse.probe_eq,
    Cost.frame,ready_eq,l,ne,e,pending_eq]
  omega

theorem occupied_eq (pw : Powers a h)
    (nz : s.value (sector p (radix h) (x/radix h+1)) ≠ 0) :
    descend ((a,s),h,p,x) = (((a,s),h,sector p (radix h) (x/radix h+1),x%radix h),43) := by
  simp [descend,Cost.bind,Cost.read,pw h le_rfl,Cost.div,Cost.mod,child_eq,
    Sparse.probe_eq,branch,Cost.eq,nz,ret]

theorem empty_eq (pw : Powers a h)
    (z : s.value (sector p (radix h) (x/radix h+1)) = 0)
    (le : sector p (radix h) (x/radix h+1) + 1 < s.size) :
    descend ((a,s),h,p,x) =
    (((a,(rise (s,sector p (radix h) (x/radix h+1),x%radix h)).1),
      h,sector p (radix h) 0,x/radix h),185) := by
  have e := (rise_spec s _ (x%radix h) le).2.2
  have k : sector p (radix h) 0 = p+2 := by simp [sector]
  simp [descend,Cost.bind,Cost.read,pw h le_rfl,Cost.div,Cost.mod,child_eq,
    Sparse.probe_eq,branch,Cost.eq,z,Cost.add,unfilled,Cost.frame,e,ret,k]

end GMP.Search.VEB

