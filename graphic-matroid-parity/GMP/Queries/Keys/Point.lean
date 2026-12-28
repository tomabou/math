import GMP.Queries.Keys.Updates

/-!
# Retrieving a row address for one comparison tag

The predicate under the returned flag uses the original row and
the computed point key. Both the comparison formula and its
negation can be handled with this interface.
-/

namespace GMP.Queries.Keys.Index

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open GMP.Queries.Keys.Buckets (Answers)

variable {X Y : Type} {T : Test X Y} {M h i : ℕ} {rate : ℕ → ℕ}
  {s : State} {rows : Multiset (Row X)} {y : Y}

abbrev TestInput (Y : Type) := (ℕ × ℕ × ℕ × ℕ) × Y
abbrev Answer := Buckets.Data × Maybe ℕ

def unpack (z : (ℕ × Bool) × Answer) : Run Answer :=
  Cost.bind (Cost.conj z.1.2 z.2.2.1) fun ok =>
  Cost.bind (Cost.div z.2.2.2 z.1.1) fun a =>
  ret (z.2.1,ok,a)

def atTag (T : Test X Y) (z : TestInput Y × Buckets.Data) : Run Answer :=
  Cost.bind (T.point ((z.1.1.2.2.1,z.1.1.2.2.2),z.1.2)) fun p =>
  Cost.bind (frame (Buckets.inspect T.kind) ((z.1.1.1,p.1),(z.1.1.2,p.2),z.2)) unpack

theorem unpack_checked : Checked Bit unpack := by certify_cost

theorem atTag_checked (v : Fast T rate) (b : Scalar Bit Y) :
    Checked Bit (atTag T) := by
  have k := T.kind.scalar
  change Checked Bit (atTag T)
  certify_cost [v.right.checked,Buckets.inspect_checked T.kind,unpack_checked]

def found (T : Test X Y) (h : ℕ) (s : Multiset (Row X)) (y : Y) (i a : ℕ) :=
  ∃ r ∈ s, r.1 = a ∧ Agree (reg T h r i) (T.point ((h,i),y)).1

theorem decode_answer {t : Maybe ℕ}
    (u : Answers (fun a => (a,i,(T.point ((h,i),y)).1.2) ∈ stock T h rows) t)
    (hi : i < tags T h) :
    Answers (found T h rows y i) ((T.point ((h,i),y)).1.1 && t.1,t.2 / tags T h) := by
  constructor
  · intro ok
    obtain ⟨p,a⟩ := Bool.and_eq_true _ _ |>.mp ok
    obtain ⟨r,hr,j,hj,enabled,eq⟩ := stock_mem.mp (u.1 a)
    simp only [Prod.mk.injEq] at eq
    obtain ⟨e,rfl,e'⟩ := eq
    refine ⟨r,hr,?_,enabled,p,e'.symm⟩
    simp only [e,addr_read hj]
  · rintro ⟨a,r,hr,_,b,c,e⟩
    apply (Bool.and_eq_true _ _).mpr
    exact ⟨c,u.2 ⟨r.1*tags T h+i,stock_mem.mpr ⟨r,hr,i,hi,b,by rw [e]⟩⟩⟩

theorem Stored.atTag (a : Stored T M h s rows) (v : Fast T rate) (legal : Legal M rows)
    (hi : i < tags T h) (y : Y) :
    let z := Index.atTag T (((tags T h,M*tags T h,h,i),y),s.2.2)
    z.1.1 = s.2.2 ∧ Answers (found T h rows y i) z.1.2 ∧
    z.2 ≤ rate h+Buckets.price T.kind h+6 := by
  let q := T.point ((h,i),y)
  let p := Buckets.inspect T.kind (((M*tags T h,h,i),q.1.2),s.2.2)
  have b := v.right.work h i hi y
  have c := a.2.query (legal.stock v h) hi b.1
  refine ⟨c.1,decode_answer c.2.1 hi,?_⟩
  have qc : q.2 ≤ rate h := b.2
  have pc : p.2 ≤ Buckets.price T.kind h := c.2.2
  change q.2 + (p.2+4+1)+1 ≤ _
  omega

end GMP.Queries.Keys.Index
