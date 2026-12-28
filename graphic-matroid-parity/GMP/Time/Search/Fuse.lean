import GMP.Time.Search.Blend

/-!
# Simulation of a single pass over the two trimmed stacks

The equivalence between a paid scalar comparison and a predecessor
rank comparison is required only on the remaining two stacks.
-/

namespace GMP.Search.Climb.Blend

open GMP.Cost GMP.Graphic UMP.HI Names Ordered.Input

variable {n m : ℕ} {a b : Cursor} {t : Keys} {x y : Node n m}
  {p q : List (Node n m)} {order : Node n m → Node n m → Bool}

structure Holds (a : Cursor) (p : List (Node n m)) : Prop where
  bound : a.1.1 + p.length = a.1.2
  item : ∀ i < p.length, p[i]?.map num = some (a.2[a.1.1+i]?.getD 0)

def stop (a : Cursor) : Cursor := ((a.1.2,a.1.2),a.2)

theorem Holds.empty (h : Holds (n := n) (m := m) a []) : a.1.1 = a.1.2 :=
  h.bound

theorem Holds.stopped (h : Holds (n := n) (m := m) a []) : a = stop a := by
  exact Prod.ext (Prod.ext h.empty rfl) rfl

theorem Holds.more (h : Holds a (x :: p)) : a.1.1 < a.1.2 := by
  rw [← h.bound,List.length_cons]
  omega

theorem Holds.first (h : Holds a (x :: p)) : head a = num x := by
  have e := h.item 0 (Nat.succ_pos _)
  exact (Option.some.inj e).symm

theorem Holds.tail (h : Holds a (x :: p)) : Holds (advance a) p := by
  refine ⟨?_,?_⟩
  · simp only [advance,← h.bound,List.length_cons]
    omega
  intro i hi
  simpa only [advance,show a.1.1+1+i = a.1.1+(i+1) by omega,List.getElem?_cons_succ]
    using h.item (i+1) (Nat.succ_lt_succ hi)

def Compatible (t : Keys) (order : Node n m → Node n m → Bool)
    (p q : List (Node n m)) :=
  ∀ x ∈ p, ∀ y ∈ q,
    decide (notLater (parentKey t (num y)) (parentKey t (num x))) = order x y

theorem Compatible.high (h : Compatible t order (x::p) q) : Compatible t order p q :=
  fun v hv => h v (List.mem_cons_of_mem _ hv)

theorem Compatible.low (h : Compatible t order p (y::q)) : Compatible t order p q :=
  fun v hv w hw => h v hv w (List.mem_cons_of_mem _ hw)

theorem Compatible.chose (h : Compatible t order (x::p) (y::q)) (l : Holds a (x::p))
    (r : Holds b (y::q)) : pick t a b = order x y := by
  rw [pick,ite_eq_left l.more,ite_eq_left r.more,l.first,r.first]
  exact h x List.mem_cons_self y List.mem_cons_self

theorem take (h : Compatible t order p q) (l : Holds a p) (r : Holds b q)
    (left : 0 < p.length + q.length) (i N : ℕ) (d : Array ℕ) :
    ∃ a' b' p' q' z, Holds a' p' ∧ Holds b' q' ∧ Compatible t order p' q' ∧
      stop a' = stop a ∧ stop b' = stop b ∧
      p.length + q.length = p'.length + q'.length + 1 ∧
      p.merge q order = z :: p'.merge q' order ∧
      (tick (i,(N,t,a,b),d)).1 = ((N,t,a',b'),d.push (num z)) := by
  rw [(tick_spec ..).1]
  cases p with
  | nil =>
    cases q with
    | nil => simp at left
    | cons y q =>
      refine ⟨a,advance b,[],q,y,l,r.tail,h.low,rfl,rfl,by simp,by simp,?_⟩
      simp [pick,l.empty,r.first]
  | cons x p =>
    cases q with
    | nil =>
      refine ⟨advance a,b,p,[],x,l.tail,r,h.high,rfl,rfl,by simp,by simp,?_⟩
      simp [pick,l.more,r.empty,l.first]
    | cons y q =>
      rw [h.chose l r,List.merge]
      by_cases e : order x y = true
      · refine ⟨advance a,b,p,y::q,x,l.tail,r,h.high,rfl,rfl,?_,?_,?_⟩
        · simp only [List.length_cons]; omega
        · rw [ite_eq_left e]
        · rw [ite_eq_left e,l.first]
      refine ⟨a,advance b,x::p,q,y,l,r.tail,h.low,rfl,rfl,?_,?_,?_⟩
      · simp only [List.length_cons]; omega
      · rw [ite_eq_right e]
      · rw [ite_eq_right e,r.first]

def pass (k i N : ℕ) (t : Keys) (a b : Cursor) (d : Array ℕ) :=
  Cost.loopFrom (fun j w => tick (j,w)) k i ((N,t,a,b),d)

theorem fuse (h : Compatible t order p q) (l : Holds a p) (r : Holds b q)
    (i N : ℕ) (d : Array ℕ) (k : ℕ) (length : p.length + q.length = k) :
    (pass k i N t a b d).1 =
      ((N,t,stop a,stop b),(d.toList ++ (p.merge q order).map num).toArray) ∧
    (pass k i N t a b d).2 ≤ 1 + 36*k := by
  induction k generalizing i d a b p q with
  | zero =>
    have : p = [] ∧ q = [] := by simpa using length
    obtain ⟨rfl,rfl⟩ := this
    simp only [pass,Cost.loopFrom]
    exact ⟨by simp [← l.stopped,← r.stopped],le_rfl⟩
  | succ k ih =>
    obtain ⟨u,v,xs,ys,z,hu,hv,c,su,sv,len,step,out⟩ := take h l r (by omega) i N d
    obtain ⟨first,cost⟩ := ih c hu hv (i+1) (d.push (num z)) (by omega)
    unfold pass at *
    rw [Cost.loopFrom,out]
    refine ⟨?_,?_⟩
    · rw [first,su,sv,step]
      simp
    have := (tick_spec i N t a b d).2
    omega

theorem combine_spec (h : Compatible t order p q) (l : Holds a p) (r : Holds b q)
    (left : a.1.1 = 0) (right : b.1.1 = 0) :
    (combine (t,a,b)).1 = ((t,stop a,stop b),((p.merge q order).map num).toArray)
    ∧ (combine (t,a,b)).2 ≤ 7 + 36*(p.length+q.length) := by
  have len : p.length + q.length = a.1.2+b.1.2 := by
    rw [← l.bound,← r.bound,left,right,Nat.zero_add,Nat.zero_add]
  obtain ⟨out,cost⟩ := fuse h l r 0 (a.1.2+b.1.2) #[] _ len
  unfold pass at out cost
  simp only [combine,Cost.bind,Cost.add,ret,Cost.extend,Cost.alloc,Cost.loop,
    Array.replicate_zero,out,List.nil_append]
  exact ⟨trivial,by omega⟩

end GMP.Search.Climb.Blend
