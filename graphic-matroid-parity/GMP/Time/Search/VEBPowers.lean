import GMP.Time.Search.VEBPredecessor

/-!
# Computing square roots for all levels by repeated squaring
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

abbrev Steps := ℕ × ℕ × Array ℕ

def square (z : Steps) : Run Steps :=
  Cost.bind (Cost.mul z.2.1 z.2.1) fun q =>
  Cost.bind (Cost.frame Cost.appendCell ((z.1,q),z.2.2,z.2.1)) fun y => ret (y.1.1,y.1.2,y.2)

def iterate (z : Steps) := Cost.loop z.1 (fun _ => square) z

def powers (h : ℕ) : Run (ℕ × Array ℕ) :=
  Cost.bind (Cost.alloc 0 0) fun a =>
  Cost.bind (iterate (h,2,a)) fun z =>
  Cost.frame Cost.appendCell (z.2.1,z.2.2,z.2.1)

theorem append_checked : Checked Bit (Cost.appendCell (Y:=ℕ)) := .appendCell (.scalar .index)

theorem square_checked : Checked Bit square := by certify_cost [append_checked]

theorem iterate_checked : Checked Bit iterate := by certify_cost [square_checked]

theorem powers_checked : Checked Bit powers := by certify_cost [iterate_checked,append_checked]

theorem square_eq (h t : ℕ) (a : Array ℕ) : square (h,t,a) = ((h,t*t,a.push t),7) := by
  simp only [square,Cost.bind,Cost.mul,Cost.frame,Cost.appendCell,ret]

theorem longer {n : ℕ} {a : Array ℕ} (len : a.size = n)
    (good : ∀ i < n, a[i]? = some (radix i)) :
    ∀ i < n+1, (a.push (radix n))[i]? = some (radix i) := by
  intro i hi
  rw [Array.getElem?_push,len]
  rcases eq_or_ne i n with eq|ne
  · simp [eq]
  simp [ne,good i (by omega)]

theorem squares (h n : ℕ) :
    ∃ a, Cost.loop n (fun _ => square) (h,2,#[]) = ((h,radix n,a),1+9*n) ∧
      a.size = n ∧ ∀ i < n, a[i]? = some (radix i) := by
  induction n with
  | zero => exact ⟨#[],rfl,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨a,r,e,v⟩ := ih
    refine ⟨_,?_,?_,longer e v⟩
    · rw [Cost.loop_succ]
      simp only [r,square_eq,radix,Prod.mk.injEq,true_and]
      omega
    simp [e]

theorem powers_eq (h : ℕ) :
    ∃ a, powers h = ((radix h,a),8+9*h) ∧ Powers a h := by
  obtain ⟨a,r,e,v⟩ := squares h h
  refine ⟨a.push (radix h),?_,fun i hi => longer e v i (Nat.lt_succ_of_le hi)⟩
  simp only [powers,Cost.bind,Cost.alloc,Array.replicate_zero,iterate,r,
    Cost.frame,Cost.appendCell,Prod.mk.injEq,true_and]
  omega

end GMP.Search.VEB

