import GMP.Queries.Ordered.Names

/-!
# Compressing occupied vertex names

The prefix table has n+1 entries. Its i-th value counts the distinct
keys strictly before position i. Looking up the first position of a
key therefore returns its dense ordinal.
-/

namespace GMP.Queries.Ordered

open GMP.Cost GMP.Reduction.ArrayCode Keys

abbrev Dense := Table × Array ℕ

def bump (x : Table × ℕ) : Run ℕ :=
  Cost.bind (get x) fun y =>
  Cost.bind (Cost.sub x.2 1) fun j =>
  Cost.bind (get (x.1,j)) fun r =>
  Cost.bind (Cost.eq r.1 y.1) fun same =>
  Cost.bind (Cost.lt 0 x.2) fun prior =>
  branch (Cost.conj prior same) (fun _ => ret 0) (fun _ => ret 1)

def step (i : ℕ) (x : Dense) : Run Dense :=
  Cost.bind (bump (x.1,i)) fun add =>
  Cost.bind (Cost.read x.2 i 0) fun y =>
  Cost.bind (Cost.add y add) fun v =>
  Cost.bind (Cost.add i 1) fun j =>
  Cost.edit x j v

def create (t : Table) : Run Dense :=
  Cost.bind (Cost.add (count t) 1) fun n =>
  Cost.bind (frame (fun k => alloc k 0) (t,n)) fun s =>
  loop (count s.1) step s

def lookup (x : Dense × ℕ) : Run ((Dense × ℕ) × ℕ) :=
  Cost.bind (frame find (x.1.2,x.1.1,x.2)) fun a =>
  Cost.bind (Cost.read a.1 a.2.2 0) fun k =>
  ret (((a.2.1.1,a.1),a.2.1.2),k)

theorem bump_expr : Expr Bit bump := by certify_cost [get_expr]
theorem create_checked : Checked Bit create := by certify_cost [bump_expr]
theorem lookup_checked : Checked Bit lookup := by certify_cost [find_checked]

def Correct (s : Dense) := Valid s.1 ∧
  ∀ i ≤ count s.1, s.2[i]? = some (distinct s.1 i).card

variable {t : Table} {i : ℕ} {s : Dense}

theorem bump_eq (t : Table) (i : ℕ) :
    bump (t,i) =
      (if 0 < i ∧ value t (i-1) = value t i then 0 else 1,16) := by
  simp [bump,Cost.bind,Cost.eq,Cost.lt,Cost.conj,Cost.sub,get_spec,branch,ret,value]
  by_cases e : 0 < i <;> by_cases eq : (record t (i-1)).1 = (record t i).1 <;> simp [e,eq]

theorem step_eq (s : Dense) (i : ℕ) :
    step i s =
      ((s.1,s.2.setIfInBounds (i+1) (load s.2 i+(bump (s.1,i)).1)),24) := by
  simp only [step,Cost.bind,Cost.read,Cost.add,Cost.edit,Cost.write,bump_eq,load]

theorem Valid.create (a : Valid t) :
    let z := Ordered.create t
    z.1.1 = t ∧ Correct z.1 ∧ z.2 ≤ 8+29*count t := by
  let n := count t
  let P := fun i (s : Dense) => s.1 = t ∧ s.2.size = n+1 ∧
    ∀ j ≤ i, s.2[j]? = some (distinct t j).card
  have init : P 0 (t,Array.replicate (n+1) 0) := by simp [P,distinct]
  have one (i) (hi : i < n) (s : Dense) (old : P i s) :
      P (i+1) (step i s).1 ∧ (step i s).2 ≤ 24 := by
    rw [step_eq]
    refine ⟨⟨old.1,by simp [old.2.1],?_⟩,le_rfl⟩
    intro j hj
    dsimp only
    have h := old.2.1
    rcases lt_or_eq_of_le hj with lt|rfl
    · simpa [ne_of_gt lt] using old.2.2 j (by omega)
    · have r := old.2.2 i le_rfl
      simp [old.1,h,hi,load,r,bump_eq,a.count_step hi]
  obtain ⟨ok,c⟩ := loop_bound P init one
  have eq : (Ordered.create t).1.1 = t := ok.1
  refine ⟨eq,?_,?_⟩
  · change Valid _ ∧ _
    rw [eq]
    exact ⟨a,ok.2.2⟩
  · simp only [Ordered.create,Cost.bind,Cost.add,frame,alloc]
    unfold n at c
    omega

theorem Correct.lookup (a : Correct s) (q : ℕ) :
    let z := Ordered.lookup (s,q)
    z.1 = ((s,q),number s.1 q) ∧ z.2 ≤ 7+bits s.1*19 := by
  have e := a.2 _ (a.1.bound q)
  change s.2[(lower s.1 q).1]? = some (number s.1 q) at e
  have tc := a.1.cost q
  simp only [Ordered.lookup,frame,find,keep,Cost.bind,Cost.read,ret,e,Option.getD_some]
  exact ⟨True.intro,by omega⟩

end GMP.Queries.Ordered
