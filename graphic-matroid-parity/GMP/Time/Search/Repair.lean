import GMP.Time.Search.Victory

/-!
# Recomputing exactly the ancestors of a changed priority
-/

namespace GMP.Search.Tournament

open GMP.Cost GMP.Queries.Digit

def changeAt (f : Names) (i x : ℕ) := fun k => if k = i then x else f k

def replace (a : Data) (B i x : ℕ) := a.setIfInBounds (B+i) (item x i)

def restore (a : Data) (j : ℕ) := a.setIfInBounds j (node a j)

variable {B j i k : ℕ} {f : Names} {a : Data}

theorem unchanged {x : Cell} (hi : i < a.size) (ne : k ≠ i/2) :
    node (a.setIfInBounds i x) k = node a k := by
  rw [node,node,get_write _ _ _ _ hi,get_write _ _ _ _ hi,
      ite_eq_right (by omega : i ≠ 2*k),ite_eq_right (by omega : i ≠ 2*k+1)]

theorem Ready.replaceAt (r : Ready B f a) (hi : i < B) (x : ℕ) :
    Broken B (changeAt f i x) (replace a B i x) ((B+i)/2) := by
  have range : B+i < a.size := by rw [r.2.size]; omega
  refine ⟨by simp [replace,r.2.size],?_,?_⟩
  · intro k hk
    rw [replace,get_write _ _ _ _ range,r.2.leaf k hk,changeAt]
    by_cases eq : k = i
    · simp [eq]
    simp [Ne.symm eq,eq]
  intro k pos upper ne
  rw [replace,get_write _ _ _ _ range,ite_eq_right (by omega : B+i ≠ k),
    unchanged range ne,r.link pos upper]

theorem Broken.repair (r : Broken B f a j) (_pos : 0 < j) (hi : j < B) :
    Broken B f (restore a j) (j/2) := by
  have range : j < a.size := by rw [r.size]; omega
  refine ⟨by simp [restore,r.size],?_,?_⟩
  · intro k hk
    rw [restore,get_write _ _ _ _ range,ite_eq_right (by omega : j ≠ B+k),r.leaf k hk]
  intro k pk hk ne
  rw [restore,unchanged range ne,get_write _ _ _ _ range]
  split
  next h => exact congrArg (node a) h
  next h => exact r.links _ pk hk (Ne.symm h)

abbrev Cursor := (ℕ × ℕ) × Data

def tick (z : ℕ × Cursor) : Run Cursor :=
  Cost.bind (Cost.div z.2.1.2 2) fun k =>
  Cost.bind (compute (z.2.2,k)) fun u =>
  Cost.edit ((z.2.1.1,k),z.2.2) k u

def repair (x : Cursor) := Cost.loop x.1.1 (fun i y => tick (i,y)) x

theorem tick_checked : Checked Bit tick := by certify_cost [compute_expr]
theorem repair_checked : Checked Bit repair := by certify_cost [tick_checked]

theorem tick_spec (h j r : ℕ) (a : Data) :
    let z := tick (r,(h,j),a)
    z.1 = ((h,j/2),restore a (j/2)) ∧ z.2 ≤ 18 := by
  obtain ⟨eq,bill⟩ := compute_spec a (j/2)
  simp only [tick,Cost.bind,Cost.div,eq,Cost.edit,Cost.write,restore]
  exact ⟨trivial,by omega⟩

theorem repair_from (e : Broken B f a (j/2)) {m : ℕ}
    (lo : 2^m ≤ j) (hi : j < 2*2^m) (cur : j < 2*B) (h r : ℕ) :
    let z := Cost.loopFrom (fun i y => tick (i,y)) m r ((h,j),a)
    Ready B f z.1.2 ∧ z.2 ≤ 1+20*m := by
  induction m generalizing j a r with
  | zero =>
    have bottom : j/2 = 0 := by simp at hi; omega
    rw [bottom] at e
    exact ⟨⟨by omega,e⟩,le_rfl⟩
  | succ m ih =>
    rw [pow_succ] at hi lo
    have p : 0 < 2^m := by positivity
    have pos : 0 < j/2 := by omega
    have now := e.repair pos (by omega)
    obtain ⟨good,cost⟩ := ih now (by omega) (by omega) (by omega) (r+1)
    obtain ⟨out,price⟩ := tick_spec h j r a
    simp only [Cost.loopFrom,out]
    exact ⟨good,by omega⟩

theorem repair_spec {h : ℕ} (r : Ready (2^h) f a) (hi : i < 2^h) (x : ℕ) :
    let z := repair ((h,2^h+i),replace a (2^h) i x)
    Ready (2^h) (changeAt f i x) z.1.2 ∧ z.2 ≤ 1+20*h :=
  repair_from (r.replaceAt hi x) (m := h) (by omega) (by omega) (by omega) h 0

end GMP.Search.Tournament

