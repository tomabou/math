import GMP.Near.Partition.Build

/-!
# Correctness and cost of graph construction
-/

namespace GMP.Near.Partition

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Archive GMP.Reduction.ArrayCode

structure Indexed {k : ℕ} (f : Bool) (z : Both k) (g : Graph) (w : Cascade.Directory.State) :
    Prop extends PhysicalGraph f z g where
  progress : Cascade.Directory.Progress (context z) z.1.1.config.K (context z).L w

def dirCost {k : ℕ} (z : Both k) := z.1.columns+z.y.a.size+1
def tableCost {k : ℕ} (f : Bool) (z : Both k) :=
  dirCost z+(Typed.capacity z.y+2)+(positions f k z+1)+4
def bill {k : ℕ} (f : Bool) (z : Both k) := layersCost z+tableCost f z+1

variable {k A B C : ℕ} {f : Bool} {s : Near.Source k} {z : Both k}

private theorem total {a b c x y z : ℕ} (h : a ≤ A*x) (g : b ≤ B*y) (t : c ≤ C*z) :
    a+(b+c+2)+2 ≤ (A+B+C+1)*(x+y+z+4) := by
  let n := x+y+z+4
  have m := h.trans (Nat.mul_le_mul_left A (show x ≤ n by unfold n; omega))
  have j := g.trans (Nat.mul_le_mul_left B (show y ≤ n by unfold n; omega))
  have k := t.trans (Nat.mul_le_mul_left C (show z ≤ n by unfold n; omega))
  change _ ≤ (A+B+C+1)*n
  have : 4 ≤ n := by unfold n; omega
  simp only [Nat.add_mul,one_mul]
  omega

theorem layoutTables_spec {x : Built k}
    {p : Cascade.Directory.Context → Run Cascade.Directory.State}
    {q : Typed.Mode → Run Typed.Arrays} {r : Both k → Run Sample.Tape}
    (h : StoredBoth f (expand x))
    (a : let z := expand x
      let y := p (context z)
      Cascade.Directory.Progress (context z) z.1.1.config.K (context z).L y.1 ∧
      y.2 ≤ A*dirCost z)
    (b : let z := expand x
      let y := q (f,z.y)
      Typed.Built (f,z.y) y.1 ∧ y.2 ≤ B*(Typed.capacity z.y+2))
    (c : let z := expand x
      let y := r z
      Exact (positions f k z) (fun i => place f k (z,i)) y.1 ∧ y.2 ≤ C*(positions f k z+1)) :
    let v := layoutTables p q r f x
    Indexed f (expand x) (Typed.assemble v.1.2.1 v.1.2.2) v.1.1 ∧
      v.2 ≤ (A+B+C+1)*tableCost f (expand x) := by
  have bound := total a.2 b.2 c.2
  simp only [layoutTables,Fixed.both,Cost.bind,ret]
  exact ⟨⟨⟨h,b.1.model _,c.1⟩,a.1⟩,bound⟩

theorem tables_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ x : Built k, StoredBoth f (expand x) →
      let v := tables F f k x
      Indexed f (expand x) (Typed.assemble v.1.2.1 v.1.2.2) v.1.1 ∧
        v.2 ≤ C*tableCost f (expand x) := by
  obtain ⟨A,p⟩ := Cascade.Directory.setup_spec F
  obtain ⟨B,q⟩ := Typed.build_spec F
  obtain ⟨C,r⟩ := publish_spec F f k
  refine ⟨A+B+C+1,?_⟩
  intro x h
  exact layoutTables_spec (p := Cascade.Directory.setup F) (q := Typed.build F) (r := publish F f k)
    h (p _ _ _ h.ready) (q (f,(expand x).y)) (r (expand x))

theorem assemble_spec {p : Near.Source k → Run (Layers k)} {q : Built k → Run Tables}
    (left : StoredBoth f (expand (s,(p s).1)) ∧ (p s).2 ≤ A*layersCost (expand (s,(p s).1)))
    (right : ∀ x : Built k, StoredBoth f (expand x) →
      let v := q x
      Indexed f (expand x) (Typed.assemble v.1.2.1 v.1.2.2) v.1.1 ∧
        v.2 ≤ B*tableCost f (expand x)) :
    let w := assemble p q s
    let z := expand (s,w.1.2.1)
    Indexed f z w.1.1 w.1.2.2 ∧ w.2 ≤ (A+B+1)*bill f z := by
  let x := (s,(p s).1)
  let z := expand x
  obtain ⟨ok,cost⟩ := right x left.1
  have l := left.2.trans (Nat.mul_le_mul_left A (show layersCost z ≤ bill f z by unfold bill; omega))
  have r := cost.trans (Nat.mul_le_mul_left B (show tableCost f z ≤ bill f z by unfold bill; omega))
  have pos : 1 ≤ bill f z := Nat.succ_pos _
  simp only [assemble,stage,Cost.bind,keep]
  refine ⟨ok,?_⟩
  change (p s).2+(q x).2+1 ≤ (A+B+1)*bill f z
  simp only [Nat.add_mul,one_mul]
  omega

theorem build_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ s : Near.Source k, Near.Ready s →
      let w := build F f k s
      let z := expand (s,w.1.2.1)
      Indexed f z w.1.1 w.1.2.2 ∧ w.2 ≤ C*bill f z := by
  obtain ⟨A,left⟩ := layers_spec F f k
  obtain ⟨B,right⟩ := tables_spec F f k
  refine ⟨A+B+1,?_⟩
  intro s h
  exact assemble_spec (p := layers F f k) (q := tables F f k) (left s h) right

end GMP.Near.Partition
