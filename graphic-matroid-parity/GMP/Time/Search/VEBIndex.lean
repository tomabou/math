import GMP.Time.Search.VEBPowers

/-!
# A reusable ordered map with a separate payload at each rank
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

abbrev Index := (ℕ × Register) × Sparse
abbrev Entry := ℕ × ℕ
abbrev Map := ℕ → Entry

def empty (h : ℕ) : Run Index :=
  Cost.bind (powers h) fun x =>
  Cost.bind (Cost.mul x.1 x.1) fun w =>
  Cost.bind (Cost.add w 1) fun n =>
  Cost.bind (Cost.frame Sparse.reserve ((h,x),n)) fun t =>
  Cost.frame Sparse.reserve ((t.1.1,t.1.2.2,t.2),t.1.2.1)

def put (w : Index × Entry) : Run Index :=
  let h := w.1.1.1
  Cost.bind (Cost.frame addKey ((h,w.1.2,w.2),w.1.1.2,h,1,w.2.1)) fun z =>
  Cost.frame Sparse.setAt ((z.1.1,z.2),z.1.2)

def get (w : Index × ℕ) : Run (Index × Entry) :=
  let h := w.1.1.1
  Cost.bind (Cost.frame predecessor ((h,w.1.2),w.1.1.2,h,1,w.2)) fun z =>
  Cost.bind (Sparse.probe (z.1.2,z.2.2)) fun x =>
  ret (((z.1.1,z.2.1),z.1.2),z.2.2,x)

def seed (z : ℕ × ℕ) : Run Index :=
  Cost.bind (Cost.frame empty (z.2,z.1)) fun b => put (b.2,1,b.1)

theorem empty_checked : Checked Bit empty := by certify_cost [powers_checked,Sparse.reserve_checked (F:=Bit)]
theorem put_checked : Checked Bit put := by certify_cost [addKey_checked,Sparse.setAt_checked (F:=Bit)]
theorem get_checked : Checked Bit get := by
  certify_cost [predecessor_checked,Sparse.probe_checked (F:=Bit)]
theorem seed_checked : Checked Bit seed := by certify_cost [empty_checked,put_checked]

theorem index_cell : Cell Bit Index :=
  .pair (.pair (.scalar .index) (.pair (.ref (.scalar .index)) .sparse)) .sparse

structure Holds (w : Index) (h : ℕ) (S : Set ℕ) : Prop where
  depth : w.1.1 = h
  powers : Powers w.1.2.1 h
  fits : Fits w.1.2.2 1 h
  data : w.2.size = radix h
  tree : Tree w.1.2.2.value 1 h S

def Maps (w : Index) (h : ℕ) (f : Map) :=
  ∃ S, Holds w h S ∧ ∀ x, 0 < x → x < radix h →
    Best S x (f x).1 ∧ (f x).2 = w.2.value (f x).1

def update (f : Map) (e : Entry) : Map :=
  fun x => if e.1 ≤ x ∧ (f x).1 ≤ e.1 then e else f x

theorem empty_spec (h : ℕ) :
    Holds (empty h).1 h ∅ ∧ (empty h).2 = 26+9*h := by
  obtain ⟨a,eq,pw⟩ := powers_eq h
  simp only [empty,Cost.bind,Cost.frame,eq,Cost.mul,Cost.add,Sparse.reserve_cost]
  refine ⟨⟨rfl,pw,⟨by decide,?_⟩,rfl,Tree.blank (by simp)⟩,by omega⟩
  rw [Sparse.reserve_size,space,Nat.add_comm]

end GMP.Search.VEB

