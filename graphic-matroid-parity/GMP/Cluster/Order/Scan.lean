import GMP.Cluster.Order.Place

/-!
# Executing the reverse scan on the draft store
-/

namespace GMP.Cluster.Order

open GMP.Cost GMP.Shell GMP.Cluster.Rake GMP.Reduction.ArrayCode

theorem place_eq (u : Draft) (j d l : ℕ) : place u j d l = (placed u j d l,2) := rfl

variable {N H i j b : ℕ} {p : Journal} {m : Table} {f : Shape} {s : Rake.State}

theorem Source.record (d : Source N H f p s) (hi : Valid (limit N) i) :
    Cost.read s.2 i spare = ((p i).code,1) := Prod.ext (d.read _ hi) rfl

theorem Source.prepare (d : Source N H f p s) (m : Table) (hi : Valid (limit N) i)
    (q : Fork i p) :
    Order.prepare s m i (p i).code = (pair p m i,14) := by
  have get : Cost.read m i nullNode = (atNode m i,1) := rfl
  simp only [Order.prepare,Cost.bind,Page.code,get,d.record (q.left_ok hi),
    d.record (q.right_ok hi),Cost.add,place_eq,ret]
  rfl

theorem put_eq (p : Journal) (m : Table) (i : ℕ) :
    put (pair p m i,m) = (writePair p m i,3) := rfl

theorem Source.step (d : Source N H f p s) (h : Ready N p m (b+1))
    (eq : limit N-j = b+1) :
    let z := Order.step j (limit N,s) m
    Ready N p z.1 b ∧ z.2 ≤ 24 := by
  have v : Valid (limit N) (b+1) := ⟨Nat.succ_pos _,by omega⟩
  simp only [Order.step,Cost.bind,Cost.sub,eq,d.record v,branch,Cost.eq,ret]
  have test : (p (b+1)).code.1 = (p (b+1)).left := rfl
  rw [test]
  rcases le_or_gt (b+1) N with low|gt
  · have t := d.tree.catalog.leaf _ ⟨v.1,low⟩
    simp only [t.left,decide_true,ite_true]
    exact ⟨h.leaf low,by decide⟩
  have q := d.tree.catalog.fork _ gt v.2
  simp only [q.left.1.ne',decide_false,Bool.false_eq_true,ite_false,d.prepare m v q,put_eq]
  exact ⟨h.advance d.tree gt v.2,le_rfl⟩

theorem Source.seed (d : Source N H f p s) (i : ℕ) :
    let z := Order.seed (limit N,s) i
    z.1 = (if i = limit N then placed (p i).code 0 0 1 else nullNode) ∧ z.2 ≤ 6 := by
  by_cases eq : i = limit N
  · subst i
    simp [Order.seed,Cost.eq,branch,Cost.bind,d.record d.tree.top,place_eq]
  simp [Order.seed,Cost.eq,branch,ret,eq]

theorem Source.initial (d : Source N H f p s) :
    let z := fill nullNode (limit N+1) (Order.seed (limit N,s))
    Ready N p z.1 (limit N) ∧ z.2 ≤ 3+(limit N+1)*13 := by
  obtain ⟨sz,get,cost⟩ := fill_spec (g := Order.seed (limit N,s)) (n := limit N+1)
    nullNode (fun i _ => (d.seed i).2)
  refine ⟨⟨sz,?_,?_,fun _ _ le gt => (gt.not_ge le).elim⟩,cost⟩
  · rw [atNode,get 0 (Nat.succ_pos _),Option.getD_some,(d.seed _).1,
      ite_eq_right (Nat.ne_of_lt d.tree.top.1)]
  rw [atNode,get _ (Nat.lt_succ_self _),Option.getD_some,(d.seed _).1,ite_eq_left rfl]

theorem Source.scan (d : Source N H f p s) :
    let z := Order.scan (limit N,s)
    Ready N p z.1 0 ∧ z.2 ≤ 20+39*limit N := by
  let P := fun j z => Ready N p z (limit N-j)
  have work (j) (lt : j < limit N) z (h : P j z) :
      P (j+1) (Order.step j (limit N,s) z).1 ∧ (Order.step j (limit N,s) z).2 ≤ 24 := by
    have eq : limit N-j = (limit N-(j+1))+1 := by omega
    unfold P at h
    rw [eq] at h
    exact d.step h eq
  obtain ⟨start,budget⟩ := d.initial
  obtain ⟨ok,cost⟩ := loop_bound P start work
  simp only [P,Nat.sub_self] at ok
  simp only [Order.scan,Cost.bind,Cost.add]
  exact ⟨ok,by omega⟩

end GMP.Cluster.Order
