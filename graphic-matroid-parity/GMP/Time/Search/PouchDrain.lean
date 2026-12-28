import GMP.Time.Search.StreetPole

/-!
# Sparse families of finite lists with scalar heads
-/

namespace GMP.Search.Pouch

open GMP.Cost GMP.Queries.Digit

abbrev Bags (A : Type) := (Sparse × Sparse) × Array (A × ℕ)

def Follows {A : Type} (a : Array (A × ℕ)) (i : ℕ) : List A → Prop
  | [] => True
  | x :: l => ∃ j, a[i]? = some (x,j) ∧ Follows a j l

structure Matches {A : Type} (s : Bags A) (n : ℕ) (f : ℕ → List A) : Prop where
  heads : s.1.1.size = n
  lengths : s.1.2.size = n
  length : ∀ i < n, s.1.2.value i = (f i).length
  spine : ∀ i < n, Follows s.2 (s.1.1.value i) (f i)

variable {A X : Type} {s : Bags A} {f : ℕ → List A} {a : Array (A × ℕ)}
  {i j b n t : ℕ} {x : A} {l : List A}

theorem Follows.push (h : Follows a i l) (v : A × ℕ) : Follows (a.push v) i l := by
  induction l generalizing i with
  | nil => trivial
  | cons x l ih =>
    obtain ⟨j,e,t⟩ := h
    have k := (Array.getElem?_eq_some_iff.mp e).choose
    exact ⟨j,by rw [Array.getElem?_push,ite_eq_right k.ne,e],ih t⟩

def empty (d : A) (n : ℕ) : Run (Bags A) :=
  Cost.bind (Cost.frame Sparse.reserve (n,n)) fun x =>
  Cost.bind (Cost.frame Sparse.reserve (x.2,x.1)) fun v =>
  Cost.extend v 0 (d,0)

def put (s : Bags A × ℕ × A) : Run (Bags A) :=
  let p := s.1.1
  let i := s.2.1
  Cost.bind (Sparse.probe (p.1,i)) fun h =>
  Cost.bind (Sparse.probe (p.2,i)) fun k =>
  Cost.bind (Cost.add k 1) fun t =>
  Cost.bind (Cost.size s.1.2) fun a =>
  Cost.bind (Cost.frame Sparse.setAt ((p.2,s.1.2,s.2,h,t),p.1,i,a)) fun v =>
  let w := v.1
  Cost.bind (Cost.frame Sparse.setAt ((v.2,w.2.1,w.2.2.1.2,w.2.2.2.1),
    w.1,w.2.2.1.1,w.2.2.2.2)) fun u =>
  Cost.frame Cost.appendCell ((u.1.1,u.2),u.1.2.1,u.1.2.2)

theorem empty_checked (d : A) (a : Scalar Bit A) : Checked Bit (empty d) := by
  unfold empty
  apply Checked.pipe (p:=fun n => Cost.frame Sparse.reserve (n,n))
    (q:=fun x => Cost.bind (Cost.frame Sparse.reserve (x.2,x.1)) fun v =>
      Cost.extend v 0 (d,0))
  · certify_cost [Sparse.reserve_checked (F:=Bit)]
  apply Checked.pipe (p:=fun x : ℕ × Sparse => Cost.frame Sparse.reserve (x.2,x.1))
    (q:=fun v => Cost.extend v 0 (d,0))
  · certify_cost [Sparse.reserve_checked (F:=Bit)]
  exact .extend (.pair a .index) (.lit .index 0) (.lit (.pair a .index) (d,0))

theorem append_checked (h : Scalar Bit A) : Checked Bit (Cost.appendCell (Y:=A × ℕ)) :=
  .appendCell (.scalar (.pair h .index))

theorem put_checked (h : Scalar Bit A) : Checked Bit (put (A:=A)) := by
  certify_cost [Sparse.probe_checked (F:=Bit),Sparse.setAt_checked (F:=Bit),append_checked h]

theorem empty_spec (d : A) (n : ℕ) :
    Matches (empty d n).1 n (fun _ => []) ∧ (empty d n).2 = 15 :=
  ⟨⟨rfl,rfl,fun _ _ => rfl,fun _ _ => trivial⟩,rfl⟩

end GMP.Search.Pouch

/-!
# Extending or retiring one sparse list
-/

namespace GMP.Search.Pouch

open GMP.Cost GMP.Queries.Digit

variable {A X : Type} {s : Bags A} {f : ℕ → List A} {a : Array (A × ℕ)}
  {i j b n t : ℕ} {x : A} {l : List A}

def cons (f : ℕ → List A) (i : ℕ) (x : A) (j : ℕ) :=
  if i = j then x::f j else f j

def erase (f : ℕ → List A) (i j : ℕ) := if i = j then [] else f j

def reset (z : Bags A × ℕ) : Run (Bags A) :=
  Cost.bind (Cost.frame Sparse.setAt ((z.1.1.1,z.1.2),z.1.1.2,z.2,0)) fun u =>
  ret ((u.1.1,u.2),u.1.2)

theorem reset_checked : Checked Bit (reset (A:=A)) := by
  certify_cost [Sparse.setAt_checked (F:=Bit)]

namespace Matches
variable (m : Matches s n f) (p : i < n)
include m p

theorem head : i < s.1.1.size := m.heads ▸ p
theorem depth : i < s.1.2.size := m.lengths ▸ p

theorem put_eq (x : A) :
    put (s,i,x) = ((((Sparse.setAt (s.1.1,i,s.2.size)).1,
      (Sparse.setAt (s.1.2,i,(f i).length+1)).1),
      s.2.push (x,s.1.1.value i)),132) := by
  simp only [put,Cost.bind,Cost.frame,Sparse.probe_eq,Cost.add,Cost.size,Cost.appendCell,
    m.length _ p,Sparse.cost_setAt (m.head p),Sparse.cost_setAt (m.depth p)]

theorem put_spec (x : A) : Matches (put (s,i,x)).1 n (cons f i x) ∧
    (put (s,i,x)).1.2.size = s.2.size+1 ∧ (put (s,i,x)).2 = 132 := by
  rw [m.put_eq p x]
  refine ⟨⟨by simp [m.heads],by simp [m.lengths],?_,?_⟩,Array.size_push ..,rfl⟩
  · intro j h
    simp only [Sparse.value_setAt (m.depth p),cons]
    split
    next u => subst j; rfl
    exact m.length j h
  intro j h
  simp only [Sparse.value_setAt (m.head p),cons]
  split
  next u => subst j; exact ⟨s.1.1.value i,by simp,(m.spine i p).push _⟩
  exact (m.spine j h).push _

theorem reset_spec : Matches (reset (s,i)).1 n (erase f i) ∧
    (reset (s,i)).1.2 = s.2 ∧ (reset (s,i)).2 = 37 := by
  simp only [reset,Cost.bind,Cost.frame,Sparse.cost_setAt (m.depth p),ret]
  refine ⟨⟨m.heads,by simp [m.lengths],?_,?_⟩,by trivial,by trivial⟩
  · intro j h
    simp only [Sparse.value_setAt (m.depth p),erase]
    split
    · rfl
    exact m.length j h
  intro j h
  unfold erase
  split
  · trivial
  exact m.spine _ h

end Matches

end GMP.Search.Pouch

/-!
# Materializing one list by a traversal of exactly its length
-/

namespace GMP.Search.Pouch

open GMP.Cost GMP.Queries.Digit

variable {A X : Type} {s : Bags A} {f : ℕ → List A} {a : Array (A × ℕ)}
  {i j b n t : ℕ} {x : A} {l : List A}

abbrev Cursor (A : Type) := (Array (A × ℕ) × ℕ) × ℕ × Array A

variable (d : A)

def step (z : Cursor A) : Run (Cursor A) :=
  Cost.bind (Cost.read z.1.1 z.2.1 (d,0)) fun v =>
  Cost.bind (Cost.frame Cost.appendCell ((z.1,v.2),z.2.2,v.1)) fun b =>
  ret (b.1.1,b.1.2,b.2)

def drive (z : Cursor A) := Cost.loop z.1.2 (fun _ => step d) z

def extra (z : Bags A × ℕ) := Cost.extend z 0 d

def traverse (b : (Bags A × ℕ) × Array A) : Run (Bags A × Array A) :=
  let z := b.1
  Cost.bind (Sparse.probe (z.1.1.1,z.2)) fun h =>
  Cost.bind (Sparse.probe (z.1.1.2,z.2)) fun t =>
  Cost.bind (Cost.frame (drive d) (b.1.1.1,(b.1.1.2,t),h,b.2)) fun u =>
  ret ((u.1,u.2.1.1),u.2.2.2)

def readAll (z : Bags A × ℕ) := Cost.bind (extra d z) (traverse d)

theorem appendA (h : Scalar Bit A) : Checked Bit (Cost.appendCell (Y:=A)) :=
  .appendCell (.scalar h)

theorem extra_checked (h : Scalar Bit A) : Checked Bit (extra d) :=
  .extend h (.lit .index 0) (.lit h d)

theorem read_expr (h : Scalar Bit A) :
    Expr Bit (fun z : Cursor A => Cost.read z.1.1 z.2.1 (d,0)) :=
  .read (.pair h .index) (.fst (.fst .arg)) (.fst (.snd .arg)) (.lit (.pair h .index) (d,0))

theorem step_checked (h : Scalar Bit A) : Checked Bit (step d) := by
  certify_cost [read_expr d h,appendA h]

theorem drive_checked (h : Scalar Bit A) : Checked Bit (drive d) :=
  .loop (.snd (.fst .arg)) (.input .snd (step_checked d h))

theorem traverse_checked (h : Scalar Bit A) : Checked Bit (traverse d) := by
  certify_cost [Sparse.probe_checked (F:=Bit),drive_checked d h]

theorem readAll_checked (h : Scalar Bit A) : Checked Bit (readAll d) :=
  .pipe (extra_checked d h) (traverse_checked d h)

theorem sequence (w : Follows a i l) (n : ℕ) (b : Array A) :
    ∃ j, Cost.loop l.length (fun _ => step d) ((a,n),i,b) =
      (((a,n),j,b++l.toArray),1+9*l.length) := by
  induction l generalizing b i with
  | nil => exact ⟨i,by simp⟩
  | cons x l ih =>
    obtain ⟨j,e,u⟩ := w
    obtain ⟨t,k⟩ := ih u (b.push x)
    refine ⟨t,?_⟩
    rw [List.length_cons,StackLoop.loop_head]
    simp only [step,Cost.bind,Cost.read,e,Option.getD_some,Cost.frame,Cost.appendCell,ret] at k ⊢
    rw [k]
    have r : b.push x ++ l.toArray = b ++ (x::l).toArray := by
      apply Array.ext'
      simp
    simp only [r,Prod.mk.injEq,true_and]
    omega

theorem readAll_spec (m : Matches s n f) (p : i < n) :
    readAll d (s,i) = ((s,(f i).toArray),54+9*(f i).length) := by
  obtain ⟨j,u⟩ := sequence d (m.spine i p) (f i).length #[]
  simp only [readAll,traverse,extra,Cost.bind,Cost.extend,Cost.alloc,Array.replicate_zero,Cost.frame,
    Sparse.probe_eq,m.length _ p,drive,u,Array.empty_append,ret,Prod.mk.injEq,true_and]
  omega

end GMP.Search.Pouch

/-!
# One-shot extraction of a complete bucket
-/

namespace GMP.Search.Pouch

open GMP.Cost GMP.Queries.Digit

variable {A X : Type} {s : Bags A} {f : ℕ → List A} {a : Array (A × ℕ)}
  {i j b n t : ℕ} {x : A} {l : List A}

def drain (d : A) (z : Bags A × ℕ) : Run (Bags A × Array A) :=
  Cost.bind (Cost.frame (readAll d) (z.2,z)) fun q =>
  Cost.bind (Cost.frame reset (q.2.2,q.2.1,q.1)) fun x =>
  ret (x.2,x.1)

theorem drain_checked (d : A) (h : Scalar Bit A) : Checked Bit (drain d) := by
  certify_cost [readAll_checked d h,reset_checked (A:=A)]

theorem drain_spec (d : A) (m : Matches s n f) (p : i < n) :
    ∃ u, drain d (s,i) = ((u,(f i).toArray),93+9*(f i).length) ∧
      Matches u n (erase f i) ∧ u.2 = s.2 := by
  obtain ⟨r,t,c⟩ := m.reset_spec p
  refine ⟨_,?_,r,t⟩
  simp only [drain,Cost.bind,Cost.frame,readAll_spec d m p,c,ret,Prod.mk.injEq,true_and]
  omega

theorem cons_now (f : ℕ → List A) (i : ℕ) (x : A) : cons f i x i = x :: f i :=
  ite_eq_left rfl

theorem cons_other (f : ℕ → List A) (x : A) (m : i ≠ j) : cons f i x j = f j :=
  ite_eq_right m

theorem erase_now (f : ℕ → List A) (i : ℕ) : erase f i i = [] := ite_eq_left rfl

theorem erase_other (f : ℕ → List A) (m : i ≠ j) : erase f i j = f j :=
  ite_eq_right m

def mass (n : ℕ) (f : ℕ → List A) := ∑ i ∈ Finset.range n, (f i).length

theorem marginal {g : ℕ → List A} (p : i < n)
    (e : ∀ j, i ≠ j → g j = f j) :
    mass n g + (f i).length = mass n f + (g i).length := by
  have q := Finset.mem_range.mpr p
  have c : (∑ j ∈ (Finset.range n).erase i, (g j).length) =
      ∑ j ∈ (Finset.range n).erase i, (f j).length :=
    Finset.sum_congr rfl (fun j h => congrArg List.length (e j (Finset.mem_erase.mp h).1.symm))
  unfold mass
  rw [← Finset.sum_erase_add _ (fun j => (g j).length) q,
    ← Finset.sum_erase_add _ (fun j => (f j).length) q,c]
  omega

theorem mass_cons (f : ℕ → List A) (p : i < n) (x : A) :
    mass n (cons f i x) = mass n f+1 := by
  have q := marginal (f:=f) (g:=cons f i x) p (fun j e => cons_other f x e)
  rw [cons_now,List.length_cons] at q
  omega

theorem mass_erase (f : ℕ → List A) (p : i < n) :
    mass n (erase f i)+(f i).length = mass n f := by
  have q := marginal (f:=f) (g:=erase f i) p (fun j e => erase_other f e)
  rwa [erase_now,List.length_nil,Nat.add_zero] at q

end GMP.Search.Pouch

