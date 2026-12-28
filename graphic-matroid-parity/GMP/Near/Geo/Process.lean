import GMP.Near.Geo.Merge

/-!
# Filling one permutation block

One pass writes the coordinates of each point in turn. The
addresses are ranks in the output permutation, so adjacent
writes in the pass need not be adjacent in memory.
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Queries.Digit GMP.Near.Micro GMP.Near.Fixed

abbrev Work := Data × Block
abbrev Tick := (Work × ℕ) × Sparse

def degree (w : Work) := w.1.1.work

def extent (w : Work) :=
  if w.2.1 ≤ w.1.1.h then w.2.1 else w.1.1.h

def steps (w : Work) := 2^(extent w)*w.1.1.k

def stepsCode : Code degree steps := by
  let len := powerCode (w := degree) (p := extent) (by fixed_formula)
    ((Poly.param _).mono (by
      intro z
      unfold degree extent Dim.work
      split <;> omega))
  exact len.mul (Code.fixed _ (by fixed_formula))

def indices (v : Tick) := (v.1.2/v.1.1.1.1.k,v.1.2%v.1.1.1.1.k)

def advanceAt (v : Tick) : Seek := ((v.1.1.1,v.2),v.1.1.2,indices v)

def keyValue (v : Tick) := entry (advanceAt v)
def install (v : Tick) := put v.2 (keyValue v).1 (keyValue v).2

def keyValueCode : Code (fun v : Tick => degree v.1.1) keyValue := by
  have pre : Move Bit (fun v : Tick × ℕ × ℕ =>
      (v.1.1.2,(v.1.1.1.1,v.1.2),v.1.1.1.2,v.2)) := by certify_cost
  have post : Move Bit (fun v : ℕ × Seek =>
      ((((v.2.1.1,v.2.2.1),v.1),v.2.1.2),v.2.2.2)) := by certify_cost
  let c : Code (fun v : Tick => degree v.1.1) indices := Code.fixed _ (by fixed_formula)
  exact c.bind (focus entryCode pre post (fun _ => rfl) (fun _ => le_rfl))

def installEdit : Edit (fun z : Work × ℕ => degree z.1) install :=
  Edit.write keyValueCode

def build (v : Work × Sparse) :=
  sweep (fun i s => install ((v.1,i),s)) v.2 (steps v.1)

def fill := Edit.acted stepsCode installEdit

theorem checkedFill : Checked Bit (fun v => Reduction.ArrayCode.keep v.1 (fill v)) :=
  Edit.checkedActed stepsCode installEdit

theorem fill_eq (v : Work × Sparse) : (fill v).1 = build v :=
  Edit.acted_eq stepsCode installEdit v

theorem fill_time :
    ∃ c d, ∀ v, (fill v).2 ≤ c*(degree v.1+1)^d*(steps v.1+1) := by
  obtain ⟨_,⟨c,d,price⟩,paid⟩ := Edit.acted_price stepsCode installEdit
  exact ⟨c,d,fun v => (paid v).trans (Nat.mul_le_mul_right _ (price _))⟩

end GMP.Near.Geo

/-!
# Disjoint destinations of permutation writes
-/

namespace GMP.Near.Geo

open GMP.Cost

def destination (d : Data) (u : Block) (i j : ℕ) :=
  d.1.index u.1 i (u.slot (u.place (coord d i) j))

def posted (d : Data) (p : Sparse) (u : Block) (i j : ℕ) :=
  read (p,destination d u i j) = j

variable {d : Data} {u v : Block} {p : Sparse} {i j t r : ℕ}

theorem dest_member (t : ℕ) (hj : u.member j) :
    u.member (u.slot (u.place (coord d t) j)) :=
  Block.slot_mem (Block.place_lt _ hj)

theorem dest_lt (ok : Good d) (hu : Block.complete d.1.h (size d) u)
    (hi : i < d.1.k) (hj : u.member j) : destination d u i j < d.1.slots :=
  Dim.index_lt hu.1 hi ((Block.covered hu (dest_member _ hj)).trans_le ok.room)

theorem dest_unique (ok : Good d)
    (hu : Block.complete d.1.h (size d) u) (hv : Block.complete d.1.h (size d) v)
    (hi : i < d.1.k) (hj : u.member j) (ht : t < d.1.k) (hr : v.member r)
    (eq : destination d u i j = destination d v t r) : u = v ∧ i = t ∧ j = r := by
  have a := dest_member (d := d) i hj
  have b := dest_member (d := d) t hr
  obtain ⟨h,axis,slot⟩ := (Dim.index_eq hi ((Block.covered hu a).trans_le ok.room)
    ht ((Block.covered hv b).trans_le ok.room)).mp eq
  have same := Block.separated h a (slot.symm ▸ b)
  subst v t
  exact ⟨rfl,rfl,Block.unique hj hr (Nat.add_left_cancel slot)⟩

theorem placed (ok : Good d) (hu : Block.complete d.1.h (size d) u)
    (cap : p.size = d.1.slots) (hi : i < d.1.k) (hj : u.member j) :
    posted d (put p (destination d u i j) j) u i j :=
  put_at ((dest_lt ok hu hi hj).trans_eq cap.symm) _

theorem protected_cell (ok : Good d)
    (hu : Block.complete d.1.h (size d) u) (hv : Block.complete d.1.h (size d) v)
    (hi : i < d.1.k) (hj : u.member j) (ht : t < d.1.k) (hr : v.member r)
    (ne : ¬(u = v ∧ i = t ∧ j = r)) (old : posted d p v t r) :
    posted d (put p (destination d u i j) j) v t r :=
  (outside (mt (dest_unique ok hu hv hi hj ht hr) ne) _).trans old

end GMP.Near.Geo

/-!
# Invariant during a single carry

At height h all earlier complete blocks and all lower blocks of
the current insertion have already been sorted. A carry adds the
unique block newly completed at height h.
-/

namespace GMP.Near.Geo

open GMP.Cost

structure Stage (d : Data) (n h : ℕ) (p : Sparse) : Prop extends Good d where
  span : size d = n+1
  capacity : p.size = d.1.slots
  listed : ∀ u, Block.built d.1.h n h u → Listed (d,p) u

structure Fresh (d : Data) (n h : ℕ) (u : Block) : Prop where
  span : size d = n+1
  next : Block.built d.1.h n (h+1) u
  free : ¬Block.built d.1.h n h u

variable {d : Data} {p : Sparse} {n h i j : ℕ} {u : Block}

theorem built_complete (span : size d = n+1) (a : Block.built d.1.h n h u) :
    Block.complete d.1.h (size d) u := by
  rw [span]
  exact a.elim Block.later And.left

theorem Fresh.done (a : Fresh d n h u) : Block.complete d.1.h (size d) u :=
  built_complete a.span a.next

theorem Fresh.height (a : Fresh d n h u) : u.1 = h := by
  rcases a.next with ok|⟨newer,lt⟩
  · exact (a.free (Or.inl ok)).elim
  exact (Nat.le_of_lt_succ lt).antisymm
    (le_of_not_gt fun earlier => a.free (Or.inr ⟨newer,earlier⟩))

theorem Stage.children (s : Stage d n h p) (a : Fresh d n h u) (pos : 0 < u.1) :
    Listed (d,p) u.left ∧ Listed (d,p) u.right := by
  obtain ⟨l,r⟩ := Block.children a.next pos
  have earlier (v : Block) (ok : Block.built d.1.h n (h+1) v) (eq : v.1 = u.1-1) :
      Listed (d,p) v := by
    apply s.listed
    have := a.height
    rcases ok with old|⟨newer,_⟩
    · exact Or.inl old
    exact Or.inr ⟨newer,by omega⟩
  exact ⟨earlier _ l rfl,earlier _ r rfl⟩

theorem Stage.preserve (s : Stage d n h p) (a : Fresh d n h u)
    (hi : i < d.1.k) (hj : u.member j) :
    Stage d n h (put p (destination d u i j) j) := by
  refine ⟨s.toGood,s.span,by rw [put_size,s.capacity],?_⟩
  intro v hv t ht r hr
  exact protected_cell s.toGood a.done (built_complete s.span hv) hi hj ht hr
    (fun eq => a.free (eq.1.symm ▸ hv)) (s.listed _ hv t ht r hr)

theorem Stage.idle (s : Stage d n h p) (low : h ≤ d.1.h) (stop : ¬Block.fire n h) :
    Stage d n (h+1) p := by
  refine ⟨s.toGood,s.span,s.capacity,?_⟩
  intro v hv
  exact s.listed v (((Block.stage low).mp hv).resolve_right (fun hn => stop hn.1))

theorem Stage.done (s : Stage d n (d.1.h+1) p) : Indexed (d,p) (size d) := by
  refine ⟨s.toGood,s.capacity,?_,le_rfl⟩
  intro u hu
  apply s.listed
  rw [Block.built_last,← s.span]
  exact hu

end GMP.Near.Geo

/-!
# Correctness of the filling pass
-/

namespace GMP.Near.Geo

open GMP.Cost GMP.Near.Micro

variable {d : Data} {p : Sparse} {n h i j x : ℕ} {u : Block}

def Processing (d : Data) (n h : ℕ) (u : Block) (x : ℕ) (p : Sparse) :=
  Stage d n h p ∧ ∀ j < u.length, ∀ i < d.1.k, j*d.1.k+i < x →
    posted d p u i (u.slot j)

theorem steps_eq (a : Fresh d n h u) : steps (d,u) = u.length*d.1.k := by
  simp only [steps,extent,a.done.1,ite_true,Block.length]

theorem put_eq (s : Stage d n h p) (a : Fresh d n h u) (hi : i < d.1.k)
    (hj : j < u.length) :
    install (((d,u),j*d.1.k+i),p) =
      put p (destination d u i (u.slot j)) (u.slot j) := by
  have pay : keyValue (((d,u),j*d.1.k+i),p) =
      (destination d u i (u.slot j),u.slot j) := by
    simp only [keyValue,advanceAt,indices,Guide.code_div _ hi,Guide.code_mod _ hi]
    exact entry_eq a.done.1 hi hj (s.children a)
  rw [install,pay]

theorem Processing.next (s : Processing d n h u x p) (a : Fresh d n h u)
    (hx : x < u.length*d.1.k) :
    Processing d n h u (x+1) (install (((d,u),x),p)) := by
  have pos : 0 < d.1.k := Nat.pos_of_ne_zero (fun eq => by simp [eq] at hx)
  let j := x/d.1.k
  let i := x%d.1.k
  have hj : j < u.length := (Nat.div_lt_iff_lt_mul pos).mpr hx
  have hi : i < d.1.k := Nat.mod_lt _ pos
  have eq : j*d.1.k+i = x := by rw [Nat.mul_comm]; exact Nat.div_add_mod x _
  have id := put_eq s.1 a hi hj
  rw [eq] at id
  rw [id]
  have m := Block.slot_mem hj
  refine ⟨s.1.preserve a hi m,?_⟩
  intro j' hj' i' hi' old
  by_cases same : u = u ∧ i = i' ∧ u.slot j = u.slot j'
  · obtain ⟨_,e,t⟩ := same
    rw [← e,← t]
    exact placed s.1.toGood a.done s.1.capacity hi m
  have prior : j'*d.1.k+i' < x := by
    by_contra! ge
    have b : j'*d.1.k+i'=j*d.1.k+i := by omega
    have e := congrArg (· / d.1.k) b
    have t := congrArg (· % d.1.k) b
    simp only [Guide.code_div _ hi',Guide.code_div _ hi] at e
    simp only [Guide.code_mod _ hi',Guide.code_mod _ hi] at t
    exact same ⟨rfl,t.symm,congrArg u.slot e.symm⟩
  exact protected_cell s.1.toGood a.done a.done hi m hi' (Block.slot_mem hj') same
    (s.2 j' hj' i' hi' prior)

theorem completed (s : Processing d n h u (u.length*d.1.k) p) : Listed (d,p) u := by
  intro i hi j hj
  obtain ⟨lt,eq⟩ := Block.index hj
  have h := s.2 _ lt i hi (Guide.code_lt hi lt)
  rw [eq] at h
  exact h

theorem stage_fill (s : Stage d n h p) (low : h ≤ d.1.h) (fired : Block.fire n h) :
    Stage d n (h+1) (fill ((d,Block.recent (n+1) h),p)).1 := by
  let u := Block.recent (n+1) h
  have a : Fresh d n h u := ⟨s.span,(Block.new low fired).1,(Block.new low fired).2⟩
  have start : Processing d n h u 0 p := ⟨s,fun _ _ _ _ lt => (Nat.not_lt_zero _ lt).elim⟩
  have result := sweep_spec (g := fun i r => install (((d,u),i),r))
    (n := u.length*d.1.k) (Processing d n h u) start (fun _ i _ v => v.next a i)
  rw [fill_eq,build,steps_eq a]
  refine ⟨s.toGood,s.span,result.1.capacity,?_⟩
  intro v hv
  rcases (Block.stage low).mp hv with old|⟨_,eq⟩
  · exact result.1.listed v old
  subst v
  exact completed result

end GMP.Near.Geo
