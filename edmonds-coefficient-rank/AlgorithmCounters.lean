import AlgorithmField
import AlgorithmRational

/-!
# Index sizes of the two rank programs

The input consists entirely of scalar cells. No unbounded natural-valued
auxiliary data is supplied. All counters and addresses are constructed
by the programs. The same time bound covers their individual bit lengths.
-/

noncomputable section
set_option autoImplicit false
namespace BoundedRank.Algorithm
open Carrier

variable {K : Type} [Field K] {r c n d : ℕ}

def Counters [Height K] {X : Type} (a : Code K X ℕ) (x : X) (z : Outcome ℕ) : Prop :=
  a.indexPeak x ≤ z.steps ∧ z.value.size ≤ z.steps

def fieldCounters {X : Type} (a : Code K X ℕ) (x : X) (z : Outcome ℕ) : Prop :=
  letI : Height K := trivialHeight K
  Counters a x z

theorem counters_of_safe [Height K] {X : Type} {p : X} {a : Code K X ℕ}
    {gx : Gauge X} (ok : a.Safe gx .nat) (h : gx.fits p 0) :
    Counters a p (a.run p) := by
  have bound := ok _ 0 h
  rw [Nat.zero_add] at bound
  exact bound

theorem direct_counters [h : Height K] (s : Budget d) (L : ℕ) (p : Input r c n K) :
    Counters (directProgram s L K r c n) p ((directProgram s L K r c n).run p) := by
  let b := directCost s L r c n 0
  let t := (certDirect (F := K) (r := r) (c := c) (n := n) s L 0).lower (direct K b)
  have e : directProgram s L K r c n = t.code :=
    erase_direct (r := r) (c := c) (n := n) (trivialHeight K) h s L 0 0 b b
  rw [e]
  exact counters_of_safe t.safe ⟨fun _ _ => trivial,fun _ _ _ => trivial⟩

theorem field_counters (s : Budget d) (L : ℕ) (p : Input r c n K) :
    fieldCounters (fieldProgram s L K r c n) p (runField (fieldProgram s L K r c n) p) := by
  letI : Height K := trivialHeight K
  let g := gridSize s n
  let b := auxBudget s L r c n g
  let t := (certBuffers K r c n g (b+g)).lower (direct K (bufferCost r c n g (b+g)))
  let u := (certAnswer (F := Aux K) (r := r) (c := c) (n := n) (g := g) s L 0 g).lower
    (Scalar.backend K (b+g))
  exact counters_of_safe (t.safe.seq u.safe) ⟨fun _ _ => trivial,fun _ _ _ => trivial⟩

end BoundedRank.Algorithm
