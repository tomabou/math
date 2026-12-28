import GMP.Time.Search.JoinImage

/-!
# Recovering an arm without materializing a path

Compress a strict arm to its list of pending block names. Read from
the endpoint back toward the fork, these names are exactly the block
names seen on repeated predecessor jumps. The last jump lands on the
particular exit of the joint block, even if two different exits of that
block occur in the two paths.
-/

namespace GMP.Search.Climb

open UMP.HI UMP.HI.Config

variable {V F : Type} {s : State V F} {x y z u : V} {a b p : List V}

def up (s : State V F) (x : V) := s.parent (s.block x)

def walk (s : State V F) (x : V) : ℕ → V
  | 0 => x
  | i+1 => up s (walk s x i)

def name (s : State V F) (x : V) (i : ℕ) := s.block (walk s x i)

def pending (s : State V F) (p : List V) := (p.filter (!s.labeled ·)).reverse

abbrev steps (s : State V F) (p : List V) := (pending s p).length

@[simp] theorem mem_pending :
    z ∈ pending s p ↔ z ∈ p ∧ s.labeled z = false := by simp [pending]

theorem walk_succ (s : State V F) (x : V) (i : ℕ) :
    walk s x (i+1) = walk s (up s x) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [walk,ih,walk]

theorem walk_mem (w : Walk s p) (hx : x ∈ p) (i : ℕ) : walk s x i ∈ p := by
  induction i with
  | zero => exact hx
  | succ i ih => exact (w.closed ih).2

theorem name_mem (w : Walk s p) (hx : x ∈ p) (i : ℕ) : name s x i ∈ p :=
  (w.closed (walk_mem w hx i)).1

theorem name_eq (eq : s.block x = s.block y) (i : ℕ) : name s x i = name s y i := by
  cases i
  · exact eq
  simp only [name,walk_succ,up,eq]

structure Route (s : State V F) (u x : V) (p : List V) : Prop where
  last : walk s x p.length = u
  stack : ∀ i, i < p.length → p[i]? = some (name s x i)

theorem Route.push (a : Route s u x p) (h : up s y = x) :
    Route s u y (s.block y :: p) where
  last := by simp only [List.length_cons,walk_succ,h,a.last]
  stack i hi := by
    cases i with
    | zero => rfl
    | succ i =>
      rw [List.getElem?_cons_succ,a.stack i (Nat.lt_of_succ_lt_succ hi),name,name,walk_succ,h]

theorem Route.replace (a : Route s u x p) (eq : s.block x = s.block y)
    (diff : s.block y ≠ s.block u) : Route s u y p where
  last := by
    have h := a.last
    cases p with
    | nil =>
      have b : x = u := h
      exact (diff (eq.symm.trans (congrArg s.block b))).elim
    | cons z p => simpa only [List.length_cons,walk_succ,up,eq] using h
  stack i hi := by rw [a.stack _ hi,name_eq eq]

theorem Route.member (a : Route s u x p) {i : ℕ} (hi : i < p.length) :
    name s x i ∈ p := by
  have eq := a.stack i hi
  rw [List.getElem?_eq_getElem hi] at eq
  exact Option.some.inj eq ▸ List.getElem_mem hi

theorem compress (forest : Forest s) (orig : Origins s)
    (w : Walk s (a ++ u :: p)) (nd : (a ++ u :: p).Nodup)
    (known : ∀ z ∈ p, s.known z = true)
    (fresh : ∀ z ∈ p, s.block z ≠ s.block u)
    (last : (u :: p).getLast? = some x) :
    Route s u x (pending s p) := by
  induction p using List.reverseRecOn generalizing x with
  | nil =>
    obtain rfl : u = x := by simpa using last
    exact ⟨rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | append_singleton p z ih =>
    have endZ : z = x := Option.some.inj ((List.getLast?_eq_some_iff.mpr ⟨u :: p,by simp⟩).symm.trans last)
    subst x
    let v := (u :: p).getLast (by simp)
    have endV : (u :: p).getLast? = some v := List.getLast?_eq_some_getLast _
    have past : v ∈ u :: p := List.getLast_mem _
    have eq : a ++ u :: (p ++ [z]) = (a ++ u :: p) ++ [z] := by simp
    rw [eq] at nd w
    have prior := w.prefix
    obtain ⟨nd',_,disjoint⟩ := List.nodup_append.mp nd
    have r := ih prior nd' (fun t ht => known t (List.mem_append_left _ ht))
      (fun t ht => fresh t (List.mem_append_left _ ht)) endV
    have lt : Link s v z :=
      (List.isChain_append.mp w.chain).2.2 v (by simp [List.getLast?_append,endV]) z (by simp)
    have new : z ∈ p ++ [z] := by simp
    have diff := fresh z new
    by_cases same : s.block v = s.block z
    · have used : s.block v ∈ a ++ u :: p := (prior.closed (List.mem_append_right _ past)).1
      have lab : s.labeled z = true := by
        apply Bool.eq_true_of_not_eq_false
        intro un
        have isZ := same.trans (forest.tracked.names.waiting z un)
        exact disjoint _ used z List.mem_cons_self isZ
      have rewrite : pending s (p ++ [z]) = pending s p := by simp [pending,lab]
      rw [rewrite]
      exact r.replace same diff
    obtain ⟨block,parent⟩ := lt.resolve_left same
    have un := orig.name z (known _ new) block
    have rewrite : pending s (p ++ [z]) = s.block z :: pending s p := by
      simp [pending,un,block]
    rw [rewrite]
    exact r.push (by rw [up,block,parent])

end GMP.Search.Climb

