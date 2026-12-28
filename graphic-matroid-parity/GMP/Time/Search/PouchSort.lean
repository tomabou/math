import GMP.Time.Search.PouchDrain

/-!
# The sequence restored by reading buckets in ascending order
-/

namespace GMP.Search.Pouch

open GMP.Cost GMP.Queries.Digit

variable {A X : Type} {s : Bags A} {f : ℕ → List A} {a : Array (A × ℕ)}
  {i j b n t : ℕ} {x : A} {l : List A}

def bins (k : A → ℕ) (l : List A) (i : ℕ) :=
  l.filter (fun x => decide (k x = i))

def collect (n : ℕ) (f : ℕ → List A) := (List.range n).flatMap f

def group (k : A → ℕ) (n : ℕ) (l : List A) := collect n (bins k l)

theorem collect_zero (f : ℕ → List A) : collect 0 f = [] := rfl

theorem collect_succ (n : ℕ) (f : ℕ → List A) :
    collect (n+1) f = collect n f ++ f n := by
  simp [collect,List.range_succ]

theorem bins_mem {k : A → ℕ} :
    x ∈ bins k l i ↔ x ∈ l ∧ k x = i := by simp [bins]

theorem collect_congr {g : ℕ → List A} (e : ∀ i < n, f i = g i) :
    collect n f = collect n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [collect_succ,collect_succ,e n (Nat.lt_succ_self n),
      ih (fun j h => e j (Nat.lt_succ_of_lt h))]

theorem collect_perm (f : ℕ → List A) (p : i < n) (x : A) :
    (collect n (cons f i x)).Perm (x::collect n f) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [collect_succ,collect_succ]
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ p) with h|rfl
    · rw [cons_other _ _ h.ne]
      exact (ih h).append_right _
    rw [cons_now,collect_congr (f:=cons f _ x) (g:=f) (fun j h => cons_other f x h.ne')]
    exact List.perm_middle

theorem group_perm {k : A → ℕ} (p : ∀ x ∈ l, k x < n) :
    (group k n l).Perm l := by
  induction l with
  | nil => simp [group,collect,bins]
  | cons x l ih =>
    have t : bins k (x::l) = cons (bins k l) (k x) x := by
      funext i
      simp [bins,cons,List.filter_cons]
    rw [group,t]
    exact (collect_perm _ (p x (List.mem_cons_self ..)) _).trans
      (.cons _ (ih fun _ h => p _ (.tail _ h)))

theorem group_pairwise {k : A → ℕ} {R : A → A → Prop}
    (tie : ∀ i < n, (bins k l i).Pairwise R)
    (cross : ∀ x ∈ l, ∀ y ∈ l, k x < k y → R x y) :
    (group k n l).Pairwise R := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    rw [group,collect_succ,List.pairwise_append]
    refine ⟨ih (fun _ a => tie _ (Nat.lt_succ_of_lt a)),tie _ (Nat.lt_succ_self _),?_⟩
    intro x u y v
    obtain ⟨i,p,q⟩ := List.mem_flatMap.mp u
    obtain ⟨d,w⟩ := bins_mem.mp q
    obtain ⟨e,r⟩ := bins_mem.mp v
    exact cross _ d _ e (w.trans_lt ((List.mem_range.mp p).trans_eq r.symm))

end GMP.Search.Pouch

/-!
# A checked counting pass with a computed scalar key
-/

namespace GMP.Search.Pouch

open GMP.Cost GMP.Queries.Digit

variable {A X : Type} {s : Bags A} {f : ℕ → List A} {a : Array (A × ℕ)}
  {i j b n t : ℕ} {x : A} {l : List A}

abbrev Pass (A X : Type) := X × Bags A

variable (key : X × A → Run ℕ) (d : A)

def distribute (z : A × Pass A X) :=
  Cost.bind (key (z.2.1,z.1)) fun k =>
  Cost.frame put (z.2.1,z.2.2,k,z.1)

def scatter := Each.run (distribute key) d

theorem distribute_checked (e : Expr Bit key) (p : Scalar Bit A) :
    Checked Bit (distribute key) := by
  certify_cost [e,put_checked p]

theorem scatter_checked (e : Expr Bit key) (p : Scalar Bit A) :
    Checked Bit (scatter key d) :=
  Each.checked p (distribute_checked key e p) d

def prepend (k : A → ℕ) (l : List A) (f : ℕ → List A) (i : ℕ) :=
  (bins k l i).reverse ++ f i

theorem prepend_cons (k : A → ℕ) (x : A) (l : List A) (f : ℕ → List A) :
    prepend k l (cons f (k x) x) = prepend k (x::l) f := by
  funext i
  by_cases h : k x = i <;> simp [prepend,cons,bins,h]

structure Keys (key : X × A → Run ℕ) (e : X) (k : A → ℕ) (n b : ℕ) (l : List A) : Prop where
  value : ∀ x ∈ l, (key (e,x)).1 = k x
  price : ∀ x ∈ l, (key (e,x)).2 ≤ b
  small : ∀ x ∈ l, k x < n

variable {key} {e : X} {k : A → ℕ} {a₀ : Array A}

theorem Keys.tail (m : Keys key e k n b (x::l)) : Keys key e k n b l :=
  ⟨fun _ h => m.value _ (.tail _ h),fun _ h => m.price _ (.tail _ h),
    fun _ h => m.small _ (.tail _ h)⟩

theorem scatter_list (m : Matches s n f) (v : Keys key e k n b l) :
    ∃ u c, Each.applyAll (distribute key) l (e,s) = ((e,u),c) ∧
      Matches u n (prepend k l f) ∧ c ≤ l.length*(b+134) := by
  induction l generalizing s f with
  | nil => exact ⟨s,0,rfl,m,Nat.zero_le _⟩
  | cons x l ih =>
    obtain ⟨g,_,p⟩ := m.put_spec (v.small x (.head _)) x
    obtain ⟨u,c,r,w,t⟩ := ih g v.tail
    refine ⟨u,(key (e,x)).2+132+1+c+1,?_,prepend_cons k x l f ▸ w,?_⟩
    · rw [Each.applyAll]
      have e₀ : distribute key (x,e,s) =
          ((e,(put (s,k x,x)).1),(key (e,x)).2+132+1) := by
        simp only [distribute,Cost.bind,Cost.frame,v.value x (.head _),p]
      simp only [e₀,Cost.bind,r]
    have := v.price x (.head _)
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem scatter_spec (m : Matches s n f) (v : Keys key e k n b a₀.toList) :
    ∃ u c, scatter key d (a₀,e,s) = ((a₀,e,u),c) ∧
      Matches u n (prepend k a₀.toList f) ∧ c ≤ 4+a₀.size*(b+137) := by
  obtain ⟨t,z,w,r,q⟩ := scatter_list m v
  refine ⟨t,z+4+3*a₀.size,?_,r,?_⟩
  · rw [scatter,Each.run_eq,w]
  rw [Array.length_toList] at q
  rw [show b+137=b+134+3 by omega,Nat.mul_add]
  omega

end GMP.Search.Pouch

/-!
# Reversing an input by a single sparse stack
-/

namespace GMP.Search.Pouch

open GMP.Cost GMP.Queries.Digit

variable {A X : Type} {s : Bags A} {f : ℕ → List A} {a : Array (A × ℕ)}
  {i j b n t : ℕ} {x : A} {l : List A}

def constant (_ : ℕ × A) : Run ℕ := ret 0

theorem constant_expr : Expr Bit (constant (A:=A)) := .value .index (.lit .index 0)

def reverse (d : A) (v : Array A) : Run (Array A) :=
  Cost.bind (Cost.frame (empty d) (v,1)) fun b =>
  Cost.bind (scatter constant d (b.1,0,b.2)) fun t =>
  Cost.bind (readAll d (t.2.2,0)) fun y =>
  ret y.2

theorem reverse_checked (d : A) (s : Scalar Bit A) : Checked Bit (reverse d) := by
  certify_cost [empty_checked d s,scatter_checked constant d constant_expr s,readAll_checked d s]

theorem one_bucket (l : List A) : bins (fun _ => 0) l 0 = l := by simp [bins]

theorem reverse_spec (d : A) (v : Array A) :
    (reverse d v).1.toList = v.toList.reverse ∧ (reverse d v).2 ≤ 76+146*v.size := by
  have e : Keys constant 0 (fun _ => 0) 1 0 v.toList :=
    ⟨fun _ _ => rfl,fun _ _ => le_rfl,fun _ _ => Nat.zero_lt_one⟩
  obtain ⟨m,h⟩ := empty_spec d 1
  obtain ⟨u,c,w,p,k⟩ := scatter_spec d m e
  simp only [reverse,Cost.bind,Cost.frame,w,readAll_spec d p Nat.zero_lt_one,h,
    prepend,one_bucket,List.append_nil,List.length_reverse,Array.length_toList,ret,
    List.toList_toArray,true_and]
  omega

theorem Keys.reverse (k : A → ℕ) {v : Array A} {key : X × A → Run ℕ} {e : X}
    (m : Keys key e k n b v.toList) (d : A) :
    Keys key e k n b (Pouch.reverse d v).1.toList := by
  rw [(reverse_spec d v).1]
  exact ⟨fun _ h => m.value _ (List.mem_reverse.mp h),fun _ h =>
    m.price _ (List.mem_reverse.mp h),fun _ h => m.small _ (List.mem_reverse.mp h)⟩

theorem unreverse (v : Array A) (k : A → ℕ) (d : A) :
    prepend k (reverse d v).1.toList (fun _ => []) = bins k v.toList := by
  funext i
  rw [(reverse_spec d v).1]
  simp [prepend,bins,List.filter_reverse]

end GMP.Search.Pouch

/-!
# Charging concatenation once per bucket and once per item
-/

namespace GMP.Search.Pouch

open GMP.Cost GMP.Queries.Digit

variable {A X : Type} {s : Bags A} {f : ℕ → List A} {a : Array (A × ℕ)}
  {i j b n t : ℕ} {x : A} {l : List A}

def append (p : A × Array A) := Cost.appendCell (p.2,p.1)

def combine (d : A) := Each.run append d

theorem append_one_checked (a : Scalar Bit A) : Checked Bit (append (A:=A)) :=
  .input (p:=fun x : A × Array A => (x.2,x.1)) (q:=Cost.appendCell) .swap (appendA a)

theorem combine_checked (d : A) (a : Scalar Bit A) : Checked Bit (combine d) :=
  Each.checked a (append_one_checked a) d

theorem append_list (l : List A) (v : Array A) :
    Each.applyAll append l v = (v ++ l.toArray,5*l.length) := by
  induction l generalizing v with
  | nil => simp [Each.applyAll,ret]
  | cons x l ih =>
    have g : v.push x ++ l.toArray = v ++ (x::l).toArray := by apply Array.ext'; simp
    rw [Each.applyAll,show append (x,v) = (v.push x,4) from rfl]
    simp only [Cost.bind,ih,g,Prod.mk.injEq,true_and,List.length_cons]
    omega

theorem combine_spec (d : A) (u v : Array A) :
    combine d (u,v) = ((u,v++u),4+8*u.size) := by
  rw [combine,Each.run_eq,append_list]
  simp only [Array.toArray_toList,Array.length_toList,Prod.mk.injEq,true_and]
  omega

abbrev Collector (A : Type) := (ℕ × Bags A) × Array A

def row (d : A) (z : ℕ × Collector A) : Run (Collector A) :=
  Cost.bind (Cost.frame (readAll d) ((z.2.1.1,z.2.2),z.2.1.2,z.1)) fun t =>
  Cost.bind (Cost.frame (combine d) ((t.1.1,t.2.1),t.2.2,t.1.2)) fun q =>
  ret (q.1,q.2.2)

def collectAll (d : A) (z : Collector A) := Cost.loop z.1.1 (fun j s => row d (j,s)) z

theorem row_checked (d : A) (s : Scalar Bit A) : Checked Bit (row d) := by
  certify_cost [readAll_checked d s,combine_checked d s]

theorem collectAll_checked (d : A) (s : Scalar Bit A) : Checked Bit (collectAll d) :=
  .loop (.fst (.fst .arg)) (row_checked d s)

theorem row_spec (d : A) (m : Matches s n f) (p : i < n) (v : Array A) :
    row d (i,(n,s),v) =
      (((n,s),v++(f i).toArray),60+17*(f i).length) := by
  simp only [row,Cost.bind,Cost.frame,readAll_spec d m p,combine_spec,List.size_toArray,
    ret,Prod.mk.injEq,true_and]
  omega

theorem columns (d : A) (m : Matches s n f) (t : i ≤ n) :
    Cost.loop i (fun j u => row d (j,u)) ((n,s),#[]) =
      (((n,s),(collect i f).toArray),1+62*i+17*(collect i f).length) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Cost.loop_succ,ih (Nat.le_of_succ_le t)]
    have h : (collect i f).toArray ++ (f i).toArray = (collect i f ++ f i).toArray := by
      apply Array.ext'
      simp
    simp only [row_spec d m t,collect_succ,h,List.length_append,
      Prod.mk.injEq,true_and]
    omega

end GMP.Search.Pouch

/-!
# Stable bounded-key sorting, with cost for each key evaluation
-/

namespace GMP.Search.Pouch

open GMP.Cost GMP.Queries.Digit

variable {A X : Type} {s : Bags A} {f : ℕ → List A} {a : Array (A × ℕ)}
  {i j b n t : ℕ} {x : A} {l : List A}

abbrev Input (A X : Type) := (X × ℕ) × Array A

def allocate (d : A) (z : ℕ × Bags A) := Cost.extend z 0 d

def sort (key : X × A → Run ℕ) (d : A) (z : Input A X) : Run (X × Array A) :=
  Cost.bind (Cost.frame (reverse d) z) fun r =>
  Cost.bind (Cost.frame (empty d) (r,r.1.2)) fun q =>
  Cost.bind (Cost.frame (scatter key d) (q.1.1.2,q.1.2,q.1.1.1,q.2)) fun w =>
  Cost.bind (Cost.frame (allocate d) (w.2.2.1,w.1,w.2.2.2)) fun t =>
  Cost.bind (Cost.frame (collectAll d) t) fun u =>
  ret (u.1,u.2.2)

theorem allocate_checked (d : A) (s : Scalar Bit A) : Checked Bit (allocate d) :=
  .extend s (.lit .index 0) (.lit s d)

theorem sort_checked {key : X × A → Run ℕ} (d : A) (s : Scalar Bit A) (u : Expr Bit key) :
    Checked Bit (sort key d) := by
  certify_cost [reverse_checked d s,empty_checked d s,scatter_checked key d u s,
    allocate_checked d s,collectAll_checked d s]

attribute [local irreducible] reverse scatter empty

variable {v : Array A} {key : X × A → Run ℕ} {e : X} {k : A → ℕ}

theorem sort_spec (d : A) (w : Keys key e k n b v.toList) :
    ∃ c, sort key d ((e,n),v) = ((e,(group k n v.toList).toArray),c) ∧
      c ≤ 102+62*n+v.size*(b+300) := by
  obtain ⟨m,h⟩ := empty_spec d n
  obtain ⟨a,c,g,r,t⟩ := scatter_spec d m (w.reverse k d)
  rw [unreverse] at r
  have l := (group_perm w.small).length_eq
  have y := columns d r le_rfl
  rw [← show group k n v.toList = collect n (bins k v.toList) from rfl,l,Array.length_toList] at y
  obtain ⟨q,p⟩ := reverse_spec d v
  have size : (reverse d v).1.size = v.size := by
    rw [← Array.length_toList,q,List.length_reverse,Array.length_toList]
  refine ⟨(reverse d v).2+(15+(c+(1+((1+62*n+17*v.size)+0+1)+1)+1)+1)+1,?_,?_⟩
  · simp only [sort,Cost.frame,Cost.bind,h,g,allocate,Cost.extend,Cost.alloc,
      Array.replicate_zero,collectAll,y,ret]
  rw [size,Nat.mul_add] at t
  rw [Nat.mul_add,show v.size*300 = 300*v.size by omega]
  omega

theorem group_ordered {k : A → ℕ} (n : ℕ) (l : List A) :
    (group k n l).Pairwise (fun x y => k x ≤ k y) := by
  apply group_pairwise _ (fun _ _ _ _ h => h.le)
  intro i _
  rw [List.pairwise_iff_getElem]
  intro x y h g _
  exact ((bins_mem.mp (List.getElem_mem h)).2.trans
    (bins_mem.mp (List.getElem_mem g)).2.symm).le

end GMP.Search.Pouch

