import GMP.Time.Search.VEBGreatest
import GMP.Time.Sparse

/-!
# Scalar programs for addresses and extremum pairs
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

def offset (z : ℕ × ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.mul z.2.1 z.2.1) fun u =>
  Cost.bind (Cost.mul u z.2.2) fun v =>
  Cost.bind (Cost.add z.1 2) fun base =>
  Cost.add base v

def child (z : ℕ × ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.add z.2.2 1) fun i =>
  offset (z.1,z.2.1,i)

def least (z : ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.add z.2 1) fun u =>
  Cost.bind (Cost.eq z.1 0) fun empty =>
  Cost.bind (Cost.lt u z.1) fun less =>
  Cost.branch (Cost.disj empty less) (fun _ => ret u) (fun _ => ret z.1)

def greatest (z : ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.add z.2 1) fun u =>
  Cost.branch (Cost.lt z.1 u) (fun _ => ret u) (fun _ => ret z.1)

def pending (z : ℕ × ℕ) : Run ℕ :=
  Cost.bind (Cost.sub z.1 1) fun u =>
  Cost.branch (Cost.lt u z.2) (fun _ => ret z.2) (fun _ => ret u)

def rise (z : Sparse × ℕ × ℕ) : Run Sparse :=
  Cost.bind (Cost.add z.2.1 1) fun j =>
  Cost.bind (Sparse.probe (z.1,z.2.1)) fun low =>
  Cost.bind (Sparse.probe (z.1,j)) fun high =>
  Cost.bind (least (low,z.2.2)) fun l =>
  Cost.bind (greatest (high,z.2.2)) fun r =>
  Cost.bind (Cost.frame Sparse.setAt ((j,r),z.1,z.2.1,l)) fun w =>
  Sparse.setAt (w.2,w.1)

theorem offset_expr : Expr Bit offset := by certify_cost
theorem child_expr : Expr Bit child := by certify_cost [offset_expr]
theorem least_expr : Expr Bit least := by certify_cost
theorem greatest_expr : Expr Bit greatest := by certify_cost
theorem pending_expr : Expr Bit pending := by certify_cost
theorem rise_checked : Checked Bit rise := by
  certify_cost [Sparse.probe_checked (F:=Bit),least_expr,greatest_expr,Sparse.setAt_checked (F:=Bit)]

theorem offset_eq (p b i : ℕ) : offset (p,b,i) = (sector p b i,7) := rfl

theorem child_eq (p b i : ℕ) : child (p,b,i) = (sector p b (i+1),9) := rfl

theorem least_eq (l x : ℕ) : least (l,x) = (newLow l x,8) := by
  by_cases z : l = 0 <;> by_cases h : x+1 < l <;>
    simp [least,Cost.bind,Cost.add,Cost.eq,Cost.lt,Cost.disj,branch,ret,newLow,z,h] <;> omega

theorem greatest_eq (h x : ℕ) : greatest (h,x) = (max h (x+1),4) := by
  by_cases a : h < x+1 <;> simp [greatest,Cost.bind,Cost.add,Cost.lt,branch,ret,a] <;> omega

theorem pending_eq (l x : ℕ) : pending (l,x) = (forwarded l x,4) := by
  by_cases a : l-1 < x <;> simp [pending,Cost.bind,Cost.sub,Cost.lt,branch,ret,a,forwarded] <;> omega

theorem rise_spec (s : Sparse) (p x : ℕ) (h : p+1 < s.size) :
    let z := rise (s,p,x)
    z.1.size = s.size ∧ Raised s.value z.1.value p x ∧ z.2 = 139 := by
  have a : p < s.size := by omega
  have b : p+1 < (Sparse.setAt (s,p,newLow (s.value p) x)).1.size := by simpa
  simp only [rise,Cost.bind,Cost.frame,Cost.add,Sparse.probe_eq,least_eq,greatest_eq,
    Sparse.size_setAt,Sparse.cost_setAt a,Sparse.cost_setAt b]
  refine ⟨trivial,⟨?_,?_,?_⟩,by decide⟩
  · simp [Sparse.value_setAt b,Sparse.value_setAt a]
  · simp [Sparse.value_setAt b]
  intro i hp hq
  simp [Sparse.value_setAt b,Sparse.value_setAt a,hp.symm,hq.symm]

end GMP.Search.VEB

