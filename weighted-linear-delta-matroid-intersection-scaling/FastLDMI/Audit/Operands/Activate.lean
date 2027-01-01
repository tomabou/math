import FastLDMI.Audit.Operands.Project

/-! # Stored closures are invoked on the charged continuation -/

open LDMI
namespace FastLDMI.Audit.Operands
open Global.Spoke Steps
noncomputable section
variable {V U K : Type}

def makeCell (p : V → ℤ) (h : V → ℕ) (x : Engine V K) (y : Writer V) :
    Evaluation (Cell V K) :=
  ⟨⟨p,h,x,y⟩,[.load,.store,.load,.store,.load,.store,.load,.store,.allocate]⟩

theorem makeCell_exact (p : V → ℤ) (h : V → ℕ) (x : Engine V K) (y : Writer V) :
    (makeCell p h x y).Emits (mkCell p h x y).val (mkCell p h x y).time :=
  ⟨rfl,rfl⟩

theorem visit_exact (i : V) (l : List V) (o : V → Engine V K) (y : V → K) :
    let t := visit l o y
    let u := o i t.val
    (visit (i::l) o y).val = u.val ∧
    (visit (i::l) o y).time = 9 + t.time + u.time := by
  refine ⟨rfl,?_⟩
  simp only [visit,Pulse.roll,Pulse.read]
  omega

variable [DecidableEq U]

theorem enlist_exact (e : U → V) (m : V → V) (r : V → Writer V)
    (D : Finset U) (i : U) (b : V → Bool) :
    let p := enlist e m r D i b
    if i ∈ D then
      let t := r (m (e i)) (e i) b
      p.val = t.val ∧ p.time = 18 + t.time
    else p.val = b ∧ p.time = 7 := by
  by_cases h : i ∈ D
  · simp only [enlist,Pulse.bind_val,Pulse.bind_time,Pulse.bit,Pulse.read,
      Pulse.test_val,Pulse.test_time,h,decide_true,↓reduceIte,true_and]
    omega
  · simp [enlist,Pulse.bit,Pulse.test,h]

/-- The callback in a matrix visit is the matrix *field* of the
record. The recursive result determines its argument and thus its cost. -/
theorem routed_engine (i : V) (l : List V) (Z : V → Cell V K) (y : V → K)
    (v : Axis V) :
    let o := (project v Z Cell.matrix).val
    let t := visit l o y
    let u := (Z i).matrix t.val
    (visit (i::l) o y).val = u.val ∧
    (visit (i::l) o y).time = 9 + t.time + u.time :=
  visit_exact i l (project v Z Cell.matrix).val y

theorem routed_writer (e : U → V) (m : V → V) (Z : V → Cell V K)
    (D : Finset U) (i : U) (b : V → Bool) (v : Axis V) :
    let p := enlist e m (project v Z Cell.support).val D i b
    if i ∈ D then
      let t := (Z (m (e i))).support (e i) b
      p.val = t.val ∧ p.time = 18 + t.time
    else p.val = b ∧ p.time = 7 :=
  enlist_exact e m (project v Z Cell.support).val D i b

end
end FastLDMI.Audit.Operands
