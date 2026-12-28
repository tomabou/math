import GMP.Time.Search.MiniFunnel

/-!
# Inserting a scalar key and retrieving threshold sets
-/

namespace GMP.Search.Mini

open GMP.Cost GMP.Queries.Digit

def initial (_ : Unit) : Run Book :=
  Cost.bind (Cost.alloc 0 0) fun b => ret (0,b)

def threshold (z : ℕ × Enquiry) : Run ((Kit × Book) × ℕ) :=
  Cost.bind (Cost.frame seek z) fun q =>
  let b := q.2.1
  Cost.bind (toNew (b.1,b.2.1,q.2.2,q.1)) fun d => ret (b,d)

def file (z : Enquiry) : Run ((Kit × Book) × ℕ) :=
  Cost.bind (Cost.frame seek (z.2.2,z)) fun q =>
  let t := q.2.1.1
  let b := q.2.1.2
  let p := q.2.2
  Cost.bind (Cost.size b.2) fun n =>
  Cost.bind (toNew (t,b.1,p,n)) fun c =>
  Cost.bind (reorder (t,b.1,p,n)) fun r =>
  Cost.bind (Cost.frame Cost.appendCell ((t,r,c),b.2,q.1)) fun w =>
  ret ((w.1.1,w.1.2.1,w.2),w.1.2.2)

theorem initial_checked : Checked Bit initial := by certify_cost
theorem threshold_checked : Checked Bit threshold := by certify_cost [seek_checked,toNew_expr]
theorem push_checked : Checked Bit (Cost.appendCell (Y:=ℕ)) := .appendCell (.scalar .index)
theorem file_checked : Checked Bit file := by
  certify_cost [seek_checked,toNew_expr,reorder_expr,push_checked]

variable {n k h x y : ℕ} {v r : Values} {t : Kit} {b : Book}

theorem initial_spec (h : 0 < k) (v : Values) :
    Files k 0 v (fun _ => 0) (initial ()).1 ∧ (initial ()).2 = 2 := by
  exact ⟨⟨h,rfl,Sorted.nil ..,(Represents.zero k).congr (by simp [ranked]),by simp⟩,rfl⟩

def limits (n : ℕ) (v : Values) (x y : ℕ) := column (fun i => i < n ∧ v i < x) y

theorem threshold_spec (g : Kit.Valid k t) (f : Files k n v r b)
    (bound : k ≤ 2^h) (x : ℕ) (hy : y < k) :
    let w := threshold (y,(t,b),h,x)
    w.1.1 = (t,b) ∧ Represents k w.1.2 (limits n v x y) ∧ w.2 ≤ 40+44*h := by
  obtain ⟨p,d,eq,c,fee⟩ := seek_spec g f bound x
  simp only [threshold,Cost.bind,Cost.frame,eq,toNew_cost,ret]
  exact ⟨trivial,g.toNew f.rank f.permutation c f.room hy,by omega⟩

theorem file_eq {d p : ℕ} (e : seek ((t,b),h,x) = (((t,b),p),d)) (count : b.2.size = n) :
    file ((t,b),h,x) = (((t,(reorder (t,b.1,p,n)).1,b.2.push x),(toNew (t,b.1,p,n)).1),d+148) := by
  simp only [file,Cost.bind,Cost.frame,e,Cost.size,count,toNew_cost,reorder_cost,
    Cost.appendCell,ret]

theorem new_position (g : Kit.Valid k t) (f : Files k n v r b) {p : ℕ}
    (c : Cut n v r x p) (space : n+1 < k) :
    Files k (n+1) (append v n x) (splice r n p) ((reorder (t,b.1,p,n)).1,b.2.push x) := by
  have q := g.reorder f.permutation c.within f.room
  generalize (reorder (t,b.1,p,n)).1 = y at q ⊢
  refine ⟨space,?_,f.rank.splice c,q,?_⟩
  · exact (Array.size_push ..).trans (congrArg (·+1) f.count)
  intro i hi
  change (b.2.push x)[i]? = some (append v n x i)
  rw [Array.getElem?_push,f.count,append]
  by_cases eq : i = n
  · rw [ite_eq_left eq,ite_eq_left eq]
  rw [ite_eq_right eq,ite_eq_right eq]
  exact f.key _ (by omega)

theorem file_spec (g : Kit.Valid k t) (f : Files k n v r b)
    (bound : k ≤ 2^h) (space : n+1 < k) (x : ℕ) :
    let w := file ((t,b),h,x)
    w.1.1.1 = t ∧ (∃ u, Files k (n+1) (append v n x) u w.1.1.2) ∧
    Represents k w.1.2 (limits n v x n) ∧ w.2 ≤ 152+44*h := by
  obtain ⟨p,d,eq,c,fee⟩ := seek_spec g f bound x
  rw [file_eq eq f.count]
  exact ⟨rfl,⟨_,new_position g f c space⟩,g.toNew f.rank f.permutation c f.room f.room,
    show d+148 ≤ 152+44*h by omega⟩

end GMP.Search.Mini
