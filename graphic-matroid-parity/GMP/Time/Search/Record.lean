import GMP.Time.Search.Connect

/-!
# Recording one wall

A fresh header receives the logical bud, the fresh or inherited
tip, and the actual round. A new port points at this header. No
identification of two cuts by a common bud takes place.
-/

namespace GMP.Search.Cuts.Book

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input GMP.Search.Union Change

abbrev Call := (ℕ × Change.Plan) × Roll.Data × Book

def record (z : Call) : Run (Roll.Data × Book) :=
  let q := z.2.2
  Cost.bind (tip (z.1,q)) fun y =>
  Cost.bind (Cost.add q.dim q.count) fun i =>
  Cost.bind (Cost.add q.count 1) fun t =>
  Cost.bind (Cost.edit ((((z.1.1,i),(q.dim,t)),(z.1.1,z.2.1),(i,q.ports),q.links),q.rows)
    i (z.1.1,y,z.1.2.round)) fun v =>
  Cost.bind (Cost.frame Links.attach ((v.1.1,v.2),v.1.2)) fun u =>
  Cost.frame setPort (u.2.1,u.1.1.1,u.1.1.2,u.2.2.1.2,u.2.2.2,u.1.2)

theorem record_checked : Checked Bit record := by
  certify_cost [tip_checked,Links.attach_checked,setPort_checked]

def joined (q : Book) (a : Links.Work) (b y k : ℕ) : Book :=
  let i := q.dim + q.count
  let z : Book := ((q.dim,q.count+1),a.1.2,a.2,q.rows.setIfInBounds i (b,y,k))
  z.assign b i

theorem record_val (b : ℕ) (q : Book) (r : Roll.Data) (d : Change.Plan) :
    (record ((b,d),r,q)).1 =
      ((q.attach b r).1.1,q.joined (q.attach b r).1.2 b (tip ((b,d),q)).1 d.round) := rfl

theorem record_cost (b : ℕ) (q : Book) (r : Roll.Data) (d : Change.Plan) :
    (record ((b,d),r,q)).2 ≤ 16 + (q.attach b r).2 := by
  change (tip ((b,d),q)).2 + (1 + (1 + (1 + ((q.attach b r).2 + 2 + 1) + 1) + 1) + 1) + 1 ≤ _
  have := tip_cost b d q
  omega

variable {n m k : ℕ} {x y z b : Node n m} {t w : State (Node n m) Bit}
  {xs : List (Node n m)} {live : Node n m → Bool} {lev : Node n m → ℕ}
  {f : Family (Node n m)} {q : Book} {r : Roll.Data} {a : Run (Roll.Data × Links.Work)}

theorem joined_spec (h : q.Holds t f) (y : Node n m) (k : ℕ)
    (ha : Attached q (f.add b xs (Family.forming w b y k)) r a) :
    (q.joined a.1.2 (num b) (num y) k).Stores (f.add b xs (Family.forming w b y k)) := by
  let N := Tree.capacity n m
  let R := q.rows.setIfInBounds (N+f.size) (num b,num y,k)
  let g : Book := ((N,f.size+1),q.ports,a.1.2.2,R)
  let v := Family.forming w b y k
  have e : q.joined a.1.2 (num b) (num y) k = g.assign (num b) (N+f.size) := by
    unfold joined
    rw [ha.hold.2,h.stores.dimension,h.stores.length]
  rw [e]
  refine ⟨rfl,rfl,(Array.size_setIfInBounds ..).trans h.stores.psize,ha.size.trans h.stores.lsize,
    (Array.size_setIfInBounds ..).trans h.stores.rsize,?_,?_,ha.parents,ha.rest⟩
  · intro x
    change elt (q.ports.setIfInBounds (num b) (N+f.size)) (num x) =
      address ((f.add b xs v).port x)
    rw [get_write _ _ _ _ (h.stores.psize.symm ▸ bound x)]
    by_cases same : x = b
    · subst x; rw [ite_eq_left rfl,Family.new_port]; rfl
    rw [ite_eq_right (Names.injective.ne same),Family.old_port same]
    exact h.stores.top x
  · intro i hi
    change R[N+i]?.getD (0,0,0) = header ((f.add b xs v).row i)
    have lt : N+f.size < q.rows.size := by
      have := h.bound
      rw [h.stores.rsize]; unfold N; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with prior|rfl
    · rw [Family.old_row prior,← h.stores.heads _ prior]
      unfold R
      rw [Array.getElem?_setIfInBounds]
      simp [Ne.symm prior.ne]
      rfl
    rw [Family.new_row]
    simp [R,lt,header,v,Family.forming]

end GMP.Search.Cuts.Book
