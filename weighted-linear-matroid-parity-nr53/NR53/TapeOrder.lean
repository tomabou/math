import NR53.TapeFold

/-! Sorting an identifier list by scalar comparisons. Each output
position is the number of strictly earlier entries in the same list. -/
set_option autoImplicit false
namespace NR53.Tape
variable {V : Type} [DecidableEq V] {F : Type} [Field F] [DecidableEq F]
    {I : Type*} {T U : I → ℝ} {e : V → ℕ} {p q : List V} {x : V}
    {lt : ℕ → ℕ → Bool}

section

def precede (lt : ℕ → ℕ → Bool) (i : ℕ) (p : Ids) :=
  fold (fun n j => if lt j i then n+1 else n) 0 p

def order (lt : ℕ → ℕ → Bool) (p : Ids) : Ids :=
  (p.1,fold (fun a i => store a (precede lt i p) i) (fun _ => 0) p)

omit [DecidableEq V] in
theorem precede_raw (lt : ℕ → ℕ → Bool) (e : V → ℕ) (x : V) (p : List V) :
    precede lt (e x) (raw e p) = p.countP (fun y => lt (e y) (e x)) := by
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p y ih =>
    rw [← push_raw,precede,fold_push,List.countP_append]
    unfold precede at ih
    rw [ih]
    cases h : lt (e y) (e x) <;> simp [h]

structure Increasing (e : V → ℕ) (lt : ℕ → ℕ → Bool) (q : List V) : Prop where
  nd : q.Nodup
  sorted : q.Pairwise (fun x y => lt (e x) (e y) = true ∧ lt (e y) (e x) = false)
  self : ∀ x ∈ q, lt (e x) (e x) = false

theorem Increasing.rank (h : Increasing e lt q) (perm : p.Perm q) (m : x ∈ q) :
    precede lt (e x) (raw e p) = q.idxOf x := by
  rw [precede_raw,List.Perm.countP_eq _ perm]
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  obtain ⟨_,a,b⟩ := List.pairwise_append.mp h.sorted
  have miss : x ∉ u := fun i => Bool.noConfusion
    ((h.self x m).symm.trans (b x i _ List.mem_cons_self).1)
  have left : u.countP (fun y => lt (e y) (e x)) = u.length :=
    List.countP_eq_length.mpr fun i hi => (b i hi _ List.mem_cons_self).1
  have right : (x :: v).countP (fun y => lt (e y) (e x)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro i hi
    rcases List.mem_cons.mp hi with rfl|w
    · simp [h.self _ m]
    · simp [((List.pairwise_cons.mp a).1 i w).2]
  rw [List.countP_append,left,right,List.idxOf_append_of_notMem miss]
  simp

end

/-! Every destination of the scatter receives the prescribed identifier.
Unwritten cells keep the initial value, including all cells past the end. -/
section

omit [DecidableEq V] in
theorem write_all {Y : Type} (e : V → ℕ) (p : List V) (a : Mem Y)
    (atKey : ℕ → ℕ) (value : ℕ → Y) (target : Mem Y)
    (right : ∀ i ∈ p, value (e i) = target (atKey (e i))) (k : ℕ) :
    fold (fun z i => store z (atKey i) (value i)) a (raw e p) k =
      (if ∃ i ∈ p, k = atKey (e i) then target k else a k) := by
  induction p using List.reverseRecOn with
  | nil => simp [fold,scan,raw]
  | append_singleton p x ih =>
    rw [← push_raw,fold_push]
    by_cases h : k = atKey (e x)
    · rw [ite_eq_left ⟨x,by simp,h⟩,h,store_same,right _ (by simp)]
    · rw [store_other _ _ h,ih (fun i m => right _ (List.mem_append_left _ m))]
      simp [or_and_right,exists_or,h]

theorem order_raw (h : Increasing e lt q) (perm : p.Perm q) :
    order lt (raw e p) = raw e q := by
  refine Prod.ext perm.length_eq ?_
  funext k
  have right : ∀ i ∈ p, id (e i) = (raw e q).2 (precede lt (e i) (raw e p)) := by
    intro i hi
    have m := perm.mem_iff.mp hi
    rw [h.rank perm m,at_id _ _ _ (List.idxOf_lt_length_of_mem m),List.getElem_idxOf]
    rfl
  unfold order
  dsimp only
  rw [write_all e p (fun _ => 0) (fun j => precede lt j (raw e p)) (fun i => i) (raw e q).2 right]
  split
  · rfl
  next no =>
    have le : q.length ≤ k := le_of_not_gt fun t =>
      have m : q[k] ∈ q := List.getElem_mem t
      no ⟨q[k],perm.mem_iff.mpr m,by rw [h.rank perm m,h.nd.idxOf_getElem k t]⟩
    simp [raw,List.getElem?_eq_none le]

end

/-! The quadratic comparison sort has two explicit scalar loops.
The comparison program is a fixed composition of primitives. -/
section
variable {X : Type} {a : I → X} {pI : I → Ids} {f : X → ℕ → ℕ → Bool}

theorem paid_precede (h : Budget T) (g : ∀ i, ((pI i).1 : ℝ) ≤ T i)
    (src : Paid F a pI T) {j : I → ℕ} (z : Paid F a j T)
    (comp : Fixed F (fun m : X × ℕ × ℕ => f m.1 m.2.1 m.2.2)) :
    Paid F a (fun i => precede (f (a i)) (j i) (pI i)) T := by
  apply (Paid.input.pair (z.pair src)).seq
  have w := Fixed.var (F := F) (X := (X × ℕ × Ids) × ℕ × ℕ)
  have t := (w.fst.fst.pair (w.snd.snd.pair w.fst.snd.fst)).seq comp
  exact paid_fold (f := fun i n k => if f (a i) k (j i) then n+1 else n)
    (U := fun _ => 1) h (fun _ => le_rfl) Paid.input.snd.snd
    ((Fixed.num 0).paid _ h) (by simpa using g)
    ((t.branch (w.snd.fst.inc (.num 1)) w.snd.fst).paid _ (fun _ => le_rfl))

theorem paid_order (h : Budget T) (u : Budget U) (size : ∀ i, ((pI i).1 : ℝ) ≤ U i)
    (src : Paid F a pI T) (vol : ∀ i, ((pI i).1 : ℝ)*U i ≤ T i)
    (comp : Fixed F (fun m : X × ℕ × ℕ => f m.1 m.2.1 m.2.2)) :
    Paid F a (fun i => order (f (a i)) (pI i)) T := by
  apply src.fst.pair
  apply (Paid.input.pair src).seq
  apply paid_fold (f := fun i z k => store z (precede (f (a i)) k (pI i)) k)
    h u Paid.input.snd ((Fixed.num 0).empty.paid _ h) vol
  let raw := ((X × Ids) × Mem ℕ × ℕ)
  have w := Fixed.var (F := F) (X := raw × ℕ × ℕ)
  have s := (w.fst.fst.fst.pair w.snd).seq comp
  have g : Budget (fun j : I × Mem ℕ × ℕ => U j.1) := fun j => u j.1
  have r := Paid.input (F := F) (a := fun j : I × Mem ℕ × ℕ => ((a j.1,pI j.1),j.2))
    (T := fun j => U j.1)
  have c := paid_precede (f := fun z : raw => f z.1.1)
    g (fun j => size j.1) r.fst.snd r.snd.snd s
  exact (r.snd.fst.pair (c.pair r.snd.snd)).thenFixed
    (Fixed.left.put Fixed.right.fst Fixed.right.snd) g

end

end NR53.Tape
