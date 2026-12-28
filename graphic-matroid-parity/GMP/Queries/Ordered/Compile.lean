import GMP.Queries.Ordered.Dense
import GMP.Structures.Stream

/-!
# Construct a directory from a scalar enumeration

All key generation runs on the supplied table of records. Sorting
is on the live length, independent of the capacity of that table.
-/

namespace GMP.Queries.Ordered

open GMP.Cost GMP.Reduction.ArrayCode GMP.Shell Keys
open GMP.Structures.Mutations (Read)

variable {E : Type} {getKey : Read E Pair} {n h c : ℕ} {z : E} {g : ℕ → Pair}

abbrev Source (E : Type) := (ℕ × ℕ) × E

def enumerate (getKey : Read E Pair) (z : Source E) :=
  keep z (fill (0,0) z.1.1 (fun i => getKey (z.2,i)))

def compile (getKey : Read E Pair) (s : Source E) : Run (E × Table) :=
  Cost.bind (enumerate getKey s) fun z => frame build (z.1.2,z.1.1,z.2)

def compress (getKey : Read E Pair) (s : Source E) : Run (E × Dense) :=
  Cost.bind (compile getKey s) (frame create)

theorem enumerate_checked (a : Expr Bit getKey) : Checked Bit (enumerate getKey) :=
  checkedFill (n := fun z : Source E => z.1.1)
    (d := fun _ => (0,0)) (g := fun z i => getKey (z.2,i))
    (.fst (.fst .arg)) (.lit (.pair .index .index) (0,0))
    (.input (.pair (.snd (.fst .arg)) (.snd .arg)) a)

theorem compile_checked (a : Expr Bit getKey) : Checked Bit (compile getKey) := by
  certify_cost [enumerate_checked a,build_checked]

theorem compress_checked (a : Expr Bit getKey) : Checked Bit (compress getKey) := by
  certify_cost [compile_checked a,create_checked]

def cost (h c : ℕ) := c+60+42*h

theorem compile_spec (src : ∀ i < n, (getKey (z,i)).1 = g i ∧ (getKey (z,i)).2 ≤ c)
    (size : n+1 ≤ 2^h) (bound : ∀ i < n, (g i).1 < 2^h) :
    let a := compile getKey ((n,h),z)
    a.1.1 = z ∧ Stores a.1.2 g n h ∧ a.2 ≤ (n+1)*(cost h c) := by
  let gen := fun i => getKey (z,i)
  have p := fill_spec (0,0) (g := gen) (fun i hi => (src i hi).2)
  have e (i) (hi : i < n) : (fill (0,0) n gen).1[i]? = some (g i) :=
    (p.2.1 i hi).trans (congrArg some (src i hi).1)
  have b := build_spec e size bound
  refine ⟨rfl,b.1,?_⟩
  have f := p.2.2
  have d := b.2
  change (fill (0,0) n gen).2+(build ((n,h),(fill (0,0) n gen).1)).2+1 ≤ _
  unfold price at d
  unfold cost
  ring_nf at d f ⊢
  omega

theorem compress_spec (src : ∀ i < n, (getKey (z,i)).1 = g i ∧ (getKey (z,i)).2 ≤ c)
    (size : n+1 ≤ 2^h) (bound : ∀ i < n, (g i).1 < 2^h) :
    let a := compress getKey ((n,h),z)
    a.1.1 = z ∧ Stores a.1.2.1 g n h ∧ Correct a.1.2 ∧ a.2 ≤ (n+1)*(cost h c+30) := by
  have p := compile_spec src size bound
  let t := (compile getKey ((n,h),z)).1.2
  have a := p.2.1.toValid.create
  refine ⟨p.1,?_,a.2.1,?_⟩
  · change Stores (create t).1.1 g n h
    rw [show (create t).1.1 = t from a.1]
    exact p.2.1
  · have r := a.2.2
    rw [p.2.1.size] at r
    have b := p.2.2
    simp only [compress,Cost.bind,frame,Nat.mul_add (n+1)]
    omega

end GMP.Queries.Ordered
