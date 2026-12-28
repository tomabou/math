import GMP.Time.Search.MiniFile

/-!
# Comparing every old key with one new threshold
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

abbrev Marked := (Kit × Book) × ℕ × ℕ × ℕ × ℕ

def measure (z : Marked) : Run ((Kit × Book) × ℕ) :=
  let h := z.2.1
  let x := z.2.2.1
  let y := z.2.2.2.1
  let n := z.2.2.2.2
  Cost.bind (Cost.frame threshold ((h,x),n,z.1,h,y)) fun q =>
  Cost.bind (Cost.frame file (q.2.2,q.2.1,q.1)) fun w =>
  ret (w.2.1,w.1)

theorem measure_checked : Checked Bit measure := by certify_cost [threshold_checked,file_checked]

abbrev Meter := (Book × Book) × ℕ

def compareR (n : ℕ) (v w : Values) : Rel := fun i j => i < n ∧ j < n ∧ v i < w j

structure Measured (k n : ℕ) (v w : Values) (a : Meter) : Prop where
  left : ∃ r, Files k n v r a.1.1
  right : ∃ r, Files k n w r a.1.2
  matrix : Represents k a.2 (compareR n v w)

variable {n k h x y : ℕ} {v r : Values} {t : Kit} {b : Book}

theorem threshold_done (g : Kit.Valid k t) (f : Files k n v r b)
    (bound : k ≤ 2^h) (x : ℕ) :
    ∃ a d, threshold (n,(t,b),h,x) = (((t,b),a),d) ∧
      Represents k a (limits n v x n) ∧ d ≤ 40+44*h := by
  obtain ⟨p,d,eq,c,fee⟩ := seek_spec g f bound x
  refine ⟨_,d+(34+0+1)+1,?_,g.toNew f.rank f.permutation c f.room f.room,by omega⟩
  simp only [threshold,Cost.bind,Cost.frame,eq,toNew_cost,ret]

theorem file_done (g : Kit.Valid k t) (f : Files k n v r b)
    (bound : k ≤ 2^h) (space : n+1 < k) (x : ℕ) :
    ∃ b' a d, file ((t,b),h,x) = (((t,b'),a),d) ∧
      (∃ u, Files k (n+1) (append v n x) u b') ∧ d ≤ 152+44*h := by
  obtain ⟨p,d,eq,c,fee⟩ := seek_spec g f bound x
  exact ⟨_,_,_,file_eq eq f.count,⟨_,new_position g f c space⟩,by omega⟩

theorem measure_spec (g : Kit.Valid k t) (f : Files k n v r b)
    (bound : k ≤ 2^h) (space : n+1 < k) (x y : ℕ) :
    ∃ b' a d, measure ((t,b),h,x,y,n) = (((t,b'),a),d) ∧
      (∃ u, Files k (n+1) (append v n x) u b') ∧ Represents k a (limits n v y n) ∧
      d ≤ 194+88*h := by
  obtain ⟨i,c,eq,r,cost⟩ := threshold_done g f bound y
  obtain ⟨b',m,d,eq',u,p⟩ := file_done g f bound space x
  refine ⟨_,_,c+(d+0+1)+1,?_,u,r,by omega⟩
  simp only [measure,Cost.bind,Cost.frame,eq,eq',ret]

end GMP.Search.Mini

