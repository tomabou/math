import GMP.Time.Search.PouchSort

/-!
# Index and space invariants for families of sparse lists
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

structure Sheet (A : Type) where
  data : Bags A
  rows : ℕ → List A

structure Ready {A : Type} (s : Sheet A) (n : ℕ) : Prop where
  lists : Matches s.data n s.rows
  beyond : ∀ i, n ≤ i → s.rows i = []
  space : mass n s.rows ≤ s.data.2.size

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A}

def initial (d : A) (n : ℕ) : Sheet A := ⟨(Pouch.empty d n).1,fun _ => []⟩

def Sheet.put (s : Sheet A) (i : ℕ) (x : A) : Sheet A :=
  ⟨(Pouch.put (s.data,i,x)).1,cons s.rows i x⟩

def Sheet.reset (s : Sheet A) (i : ℕ) : Sheet A :=
  ⟨(Pouch.reset (s.data,i)).1,erase s.rows i⟩

theorem ready_initial (d : A) (n : ℕ) : Ready (initial d n) n :=
  ⟨(empty_spec d n).1,fun _ _ => rfl,by simp [mass,initial]⟩

theorem Ready.put (h : Ready s n) (v : i < n) (x : A) :
    Ready (s.put i x) n := by
  obtain ⟨m,g,_⟩ := h.lists.put_spec v x
  refine ⟨m,fun j l => (cons_other _ _ (v.trans_le l).ne).trans (h.beyond j l),?_⟩
  simp only [Sheet.put,mass_cons s.rows v x,g]
  exact Nat.succ_le_succ h.space

theorem Ready.reset (h : Ready s n) (v : i < n) :
    Ready (s.reset i) n := by
  obtain ⟨m,g,_⟩ := h.lists.reset_spec v
  refine ⟨m,fun j l => (erase_other _ (v.trans_le l).ne).trans (h.beyond j l),?_⟩
  simp only [Sheet.reset,g]
  exact (Nat.le_add_right _ _).trans ((mass_erase s.rows v).le.trans h.space)

theorem put_spec (h : Ready s n) (v : i < n) (x : A) :
    Pouch.put (s.data,i,x) = ((s.put i x).data,132) :=
  Prod.ext rfl (h.lists.put_spec v x).2.2

theorem reset_spec (h : Ready s n) (v : i < n) :
    Pouch.reset (s.data,i) = ((s.reset i).data,37) :=
  Prod.ext rfl (h.lists.reset_spec v).2.2

theorem drain_spec (d : A) (h : Ready s n) (v : i < n) :
    Pouch.drain d (s.data,i) = (((s.reset i).data,(s.rows i).toArray),93+9*(s.rows i).length) := by
  simp only [Pouch.drain,Cost.bind,Cost.frame,readAll_spec d h.lists v,reset_spec h v,
    ret,Prod.mk.injEq,true_and]
  omega

end GMP.Search.Hub

/-!
# Length credit held until the first write of a mark
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

def owing (s : Sheet A) (m : Sparse) (i : ℕ) :=
  if m.value i = 0 then (s.rows i).length else 0

def credit (n : ℕ) (s : Sheet A) (m : Sparse) :=
  ∑ i ∈ Finset.range n, owing s m i

def update (m : Sparse) (i t : ℕ) := (Sparse.setAt (m,i,t)).1

theorem update_size (m : Sparse) (i t : ℕ) : (update m i t).size = m.size :=
  Sparse.size_setAt ..

theorem update_at (p : i < m.size) (t : ℕ) : (update m i t).value i = t := by
  rw [update,Sparse.value_setAt p,ite_eq_left rfl]

theorem update_other (p : i < m.size) (t : ℕ) (r : i ≠ j) :
    (update m i t).value j = m.value j := by
  rw [update,Sparse.value_setAt p,ite_eq_right r]

theorem set_eq (p : i < m.size) (t : ℕ) : Sparse.setAt (m,i,t) = (update m i t,36) :=
  Prod.ext rfl (Sparse.cost_setAt p t)

theorem credit_bound (r : Ready s n) (m : Sparse) : credit n s m ≤ s.data.2.size :=
  (Finset.sum_le_sum (s:=Finset.range n) (f:=owing s m) (g:=fun i => (s.rows i).length)
    (fun i _ => by unfold owing; split <;> omega)).trans r.space

theorem adjust {s' : Sheet A} {m' : Sparse} (p : i < n)
    (e : ∀ j, i ≠ j → owing s' m' j = owing s m j) :
    credit n s' m' + owing s m i = credit n s m + owing s' m' i := by
  have q := Finset.mem_range.mpr p
  have t : (∑ j ∈ (Finset.range n).erase i, owing s' m' j) =
      ∑ j ∈ (Finset.range n).erase i, owing s m j :=
    Finset.sum_congr rfl (fun j h => e j (Finset.mem_erase.mp h).1.symm)
  unfold credit
  rw [← Finset.sum_erase_add _ (owing s' m') q,← Finset.sum_erase_add _ (owing s m) q,t]
  omega

theorem credit_put (p : i < n) (s : Sheet A) (m : Sparse) (x : A) :
    credit n (s.put i x) m ≤ credit n s m+1 := by
  have q := adjust (s:=s) (m:=m) (s':=s.put i x) (m':=m) p
    (fun j f => by simp only [owing,Sheet.put,cons_other _ _ f])
  simp only [owing,Sheet.put,cons_now,List.length_cons] at q ⊢
  split at q <;> omega

theorem credit_set (p : i < n) (e : m.size = n) (t : ℕ) (s : Sheet A) :
    credit n s (update m i t) + owing s m i = credit n s m + owing s (update m i t) i :=
  adjust p (fun j f => by rw [owing,owing,update_other (e ▸ p) t f])

theorem credit_paid (p : i < n) (e : m.size = n)
    (k : m.value i = 0) (v : 0 < t) (s : Sheet A) :
    credit n s (update m i t) + (s.rows i).length = credit n s m := by
  have q := credit_set p e t s
  rwa [owing,ite_eq_left k,owing,update_at (e ▸ p),ite_eq_right v.ne',Nat.add_zero] at q

end GMP.Search.Hub

/-!
# Appending all neighboring tasks at a first mark
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

abbrev Jobs := Pair
abbrev Queue := ℕ × Edges

def fanOne (z : ℕ × Queue) : Run Queue :=
  Cost.frame Cost.appendCell (z.2.1,z.2.2,z.2.1,z.1)

def fan := Each.run fanOne 0

def schedule (z : (Bags ℕ × Edges) × ℕ) : Run (Bags ℕ × Edges) :=
  Cost.bind (Cost.frame (readAll 0) ((z.1.2,z.2),z.1.1,z.2)) fun b =>
  Cost.bind (Cost.frame fan (b.2.1,b.2.2,b.1.2,b.1.1)) fun t =>
  ret (t.1,t.2.2.2)

theorem fanOne_checked : Checked Bit fanOne := by certify_cost [Street.push_checked]

theorem fan_checked : Checked Bit fan := Each.checked .index fanOne_checked _

theorem schedule_checked : Checked Bit schedule := by
  certify_cost [readAll_checked 0 .index,fan_checked]

def jobs (i : ℕ) (l : List ℕ) := l.map (fun j => (i,j))

theorem jobs_length (i : ℕ) (l : List ℕ) : (jobs i l).length = l.length := List.length_map ..

theorem jobs_mem {p : Pair} {r : List ℕ} :
    p ∈ jobs i r ↔ p.1 = i ∧ p.2 ∈ r := by
  rcases p with ⟨j,k⟩
  simp [jobs,eq_comm,and_comm]

theorem fanOne_spec (l : List ℕ) (i : ℕ) (a : Edges) :
    Each.applyAll fanOne l (i,a) = ((i,a++(jobs i l).toArray),5*l.length) := by
  induction l generalizing a with
  | nil => simp [Each.applyAll,ret,jobs]
  | cons j l ih =>
    have e : a.push (i,j) ++ (jobs i l).toArray = a ++ (jobs i (j::l)).toArray := by
      apply Array.ext'
      simp [jobs]
    rw [Each.applyAll,show fanOne (j,i,a) = ((i,a.push (i,j)),4) from rfl]
    simp only [Cost.bind,ih,e,Prod.mk.injEq,true_and,List.length_cons]
    omega

theorem fan_spec (v : Array ℕ) (i : ℕ) (a : Edges) :
    fan (v,i,a) = ((v,i,a++(jobs i v.toList).toArray),4+8*v.size) := by
  rw [fan,Each.run_eq,fanOne_spec]
  simp only [Array.length_toList,Prod.mk.injEq,true_and]
  omega

theorem schedule_spec (h : Ready B n) (p : i < n) (a : Edges) :
    schedule ((B.data,a),i) =
      ((B.data,a++(jobs i (B.rows i)).toArray),60+17*(B.rows i).length) := by
  simp only [schedule,Cost.bind,Cost.frame,readAll_spec 0 h.lists p,fan_spec,
    List.size_toArray,ret,Prod.mk.injEq,true_and]
  omega

end GMP.Search.Hub

/-!
# One checked mark and the tasks released by that mark
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

abbrev Pad := ((Bags ℕ × Edges) × Sparse) × Array ℕ
abbrev Work (F : Type) := (F × ℕ) × Pad

def pad (B : Sheet ℕ) (m : Sparse) (a : Edges) (v : Array ℕ) : Pad :=
  (((B.data,a),m),v)

def work (e : F) (t : ℕ) (B : Sheet ℕ) (m : Sparse) (a : Edges) (v : Array ℕ) : Work F :=
  ((e,t),pad B m a v)

def write (z : (ℕ × ℕ) × Pad) : Run Pad :=
  let i := z.1.1
  let x := z.1.2
  let m := z.2.1.2
  Cost.bind (Cost.frame Sparse.setAt ((z.2.1.1,z.2.2,i),m,i,x)) fun q =>
  Cost.bind (Cost.frame schedule ((q.2,q.1.2),q.1.1,q.1.2.2)) fun y =>
  Cost.frame Cost.appendCell ((y.2,y.1.1),y.1.2)

def visit (z : Work F × ℕ) :=
  Cost.bind (Sparse.probe (z.1.2.1.2,z.2)) fun p =>
  Cost.eq p 0

abbrev Guard (F : Type) := F × ℕ → Run Bool

def raise (guard : Guard F) (z : Work F × ℕ) : Run (Work F) :=
  Cost.branch (visit z)
    (fun _ => Cost.branch (guard (z.1.1.1,z.2))
      (fun _ => Cost.frame write (z.1.1,(z.2,z.1.1.2),z.1.2))
      (fun _ => ret z.1))
    (fun _ => ret z.1)

theorem write_checked : Checked Bit write := by
  certify_cost [Sparse.setAt_checked (F:=Bit),schedule_checked,appendA .index]

theorem visit_expr : Expr Bit (visit (F:=F)) := by
  certify_cost [Sparse.probe_checked (F:=Bit)]

theorem raise_checked {guard : Guard F} (q : Expr Bit guard) : Checked Bit (raise guard) := by
  certify_cost [visit_expr (F:=F),q,write_checked]

theorem write_spec (w : Ready B n) (b : m.size=n) (p : i < n) (t : ℕ)
    (a : Edges) (v : Array ℕ) :
    write ((i,t),pad B m a v) =
      (pad B (update m i t) (a++(jobs i (B.rows i)).toArray) (v.push i),102+17*(B.rows i).length) := by
  simp only [write,pad,Cost.bind,Cost.frame,set_eq (show i < m.size from b ▸ p),
    schedule_spec w p,Cost.appendCell,Prod.mk.injEq,true_and]
  omega

theorem visit_spec (e : F) (t : ℕ) (B : Sheet ℕ) (m : Sparse) (a : Edges)
    (v : Array ℕ) (i : ℕ) :
    visit (work e t B m a v,i) = (decide (m.value i = 0),26) := rfl

end GMP.Search.Hub

/-!
# A work queue with a checked early exit and a finite fuel bound
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

abbrev Timer (F : Type) := ℕ × Work F

def pick (f : Guard F) (z : ℕ × Work F) : Run (Work F × Bool) :=
  let a := z.2.2.1.1.2
  Cost.bind (Cost.size a) fun t =>
  Cost.branch (Cost.lt z.1 t)
    (fun _ =>
      Cost.bind (Cost.read a z.1 (0,0)) fun e =>
      Cost.bind (raise f (z.2,e.2)) fun y =>
      ret (y,false))
    (fun _ => ret (z.2,true))

def tick (f : Guard F) (z : ℕ × Timer F) : Run (Timer F × Bool) :=
  Cost.bind (Cost.frame (pick f) (z.2.1,z.1,z.2.2)) fun u =>
  ret ((u.1,u.2.1),u.2.2)

def drive (f : Guard F) (t : Timer F) :=
  Cost.repeatUntil t.1 (fun i w => tick f (i,w)) t

abbrev Input (F : Type) := (F × ℕ) × (Bags ℕ × Edges) × Sparse

def allocate (z : ℕ × Input F) := Cost.extend z 0 0

theorem allocate_checked : Checked Bit (allocate (F:=F)) := by certify_cost

def init (x : Input F) : Run (Timer F) :=
  Cost.bind (Cost.size x.2.1.1.2) fun p =>
  Cost.bind (Cost.size x.2.1.2) fun n =>
  Cost.bind (Cost.add p n) fun m =>
  Cost.bind (Cost.add m 1) fun t =>
  Cost.bind (allocate (t,x)) fun y =>
  ret (y.1.1,y.1.2.1,y.1.2.2,y.2)

def run (f : Guard F) (z : Input F) : Run (Work F) :=
  Cost.bind (init z) fun q =>
  Cost.bind (drive f q) fun w =>
  ret w.2

theorem pick_checked (h : Expr Bit guard) : Checked Bit (pick guard) := by
  certify_cost [raise_checked h]

theorem tick_checked (h : Expr Bit guard) : Checked Bit (tick guard) := by
  certify_cost [pick_checked h]

theorem drive_checked (h : Expr Bit guard) : Checked Bit (drive guard) :=
  .repeatUntil (.fst .arg) (tick_checked h)

theorem init_checked : Checked Bit (init (F:=F)) := by certify_cost [allocate_checked (F:=F)]

theorem run_checked (h : Expr Bit guard) : Checked Bit (run guard) := by
  certify_cost [init_checked (F:=F),drive_checked h]

def start (e : F) (t : ℕ) (B : Sheet ℕ) (m : Sparse) (a : Edges) : Input F :=
  ((e,t),(B.data,a),m)

def fuel (B : Sheet ℕ) (a : Edges) := B.data.2.size+a.size+1

theorem init_eq (e : F) (t : ℕ) (B : Sheet ℕ) (m : Sparse) (a : Edges) :
    init (start e t B m a) = ((fuel B a,work e t B m a #[]),10) := rfl

end GMP.Search.Hub

/-!
# One transition of a filtered propagation
-/

namespace GMP.Search.Hub

open GMP.Cost GMP.Queries.Digit Street Pouch

variable {A : Type} {n i j k t : ℕ} {x : A} {s : Sheet A} {m : Sparse}
  {D D' : System} {L : Links} {a : Edges} {l : List Pair}

variable {B : Sheet ℕ} {g : ℕ → Bool} {v : Array ℕ} {F : Type} {e : F}

variable {guard : Guard F} {c p r : ℕ} {m' : Sparse} {a' : Edges} {v' : Array ℕ}

structure Bounded (guard : Guard F) (e : F) (n c : ℕ) (g : ℕ → Bool) : Prop where
  eval : ∀ j < n, (guard (e,j)).1 = g j
  cost : ∀ j < n, (guard (e,j)).2 ≤ c

inductive Step (B : Sheet ℕ) (g : ℕ → Bool) (t i : ℕ)
    (m : Sparse) (a : Edges) (v : Array ℕ) :
    Sparse → Edges → Array ℕ → Prop where
  | skip : (g i = true → m.value i ≠ 0) → Step B g t i m a v m a v
  | set : m.value i = 0 → g i = true →
      Step B g t i m a v (update m i t) (a ++ (jobs i (B.rows i)).toArray) (v.push i)

attribute [local irreducible] write visit

theorem raise_spec (h : Bounded guard e n c g) (w : Ready B n) (b : m.size = n)
    (q : i < n) (t : ℕ) (a : Edges) (v : Array ℕ) :
    ∃ m' a' v' d, raise guard (work e t B m a v,i) =
      (work e t B m' a' v',d) ∧ Step B g t i m a v m' a' v' ∧
      d + 17*a.size ≤ 130+c+17*a'.size := by
  have y := h.cost _ q
  by_cases k : m.value i = 0
  · cases f : g i with
    | false =>
      refine ⟨m,a,v,26+((guard (e,i)).2+0+1)+1,?_,.skip (fun d => (Bool.false_ne_true
        (f.symm.trans d)).elim),by omega⟩
      rw [raise]; unfold Cost.branch; rw [visit_spec]
      simp only [k,decide_true,ite_true,work,h.eval _ q,
        f,Bool.false_eq_true,ite_false,ret]
    | true =>
      refine ⟨_,_,_,26+((guard (e,i)).2+(102+17*(B.rows i).length)+1)+1,?_,.set k f,?_⟩
      · rw [raise]; unfold Cost.branch; rw [visit_spec]
        simp only [k,decide_true,ite_true,work,h.eval _ q,f,Cost.frame,
          write_spec w b q]
      simp only [Array.size_append,List.size_toArray,jobs_length]
      omega
  refine ⟨m,a,v,27,?_,.skip (fun _ => k),by omega⟩
  rw [raise]; unfold Cost.branch; rw [visit_spec]
  simp only [k,decide_false,Bool.false_eq_true,ite_false,ret]

theorem tick_cost (guard : Guard F) {y : Work F} (h : y.2.1.1.2[i]? = some (j,k))
    (r : ℕ) :
    tick guard (i,r,y) =
      (((r,(raise guard (y,k)).1),false),(raise guard (y,k)).2+8) := by
  have l := (Array.getElem?_eq_some_iff.mp h).choose
  simp only [tick,pick,Cost.bind,Cost.frame,Cost.branch,Cost.size,Cost.lt,l,decide_true,
    ite_true,Cost.read,h,Option.getD_some,ret,Prod.mk.injEq,true_and]
  omega

theorem tick_stop (guard : Guard F) {y : Work F} (h : y.2.1.1.2.size ≤ i) (r : ℕ) :
    tick guard (i,r,y) = (((r,y),true),5) := by
  simp only [tick,pick,Cost.bind,Cost.frame,Cost.branch,Cost.size,Cost.lt,
    Nat.not_lt.mpr h,decide_false,Bool.false_eq_true,ite_false,ret]

end GMP.Search.Hub

