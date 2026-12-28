import GMP.Capped.Policy
import GMP.Outer.Code

/-!
# Checked table adapter

The layer policy has already computed the unmodified integer quota.
The adapter compares the regime tag, computes the square and performs
one division and one comparison in the J3 case. All instructions
are included each time the outer program starts a table.
-/

namespace GMP.Capped

open GMP.Cost

abbrev Call := Outer.Params × Outer.Board

def choose (z : Call) : Run ℕ :=
  Cost.branch (Cost.eq z.1.2.2.1 2)
    (fun _ => Cost.bind (Cost.mul z.1.1 z.1.1) fun sq =>
      Cost.bind (Cost.div z.2.1.1 sq) fun b =>
      Cost.branch (Cost.le z.1.2.1 b) (fun _ => ret z.1.2.1) (fun _ => ret b))
    (fun _ => ret z.1.2.1)

def adjust (z : Call × ℕ) : Call := ((z.1.1.1,z.2,z.1.1.2.2),z.1.2)

def table (p : Outer.Backend) (z : Call) := Cost.bind (choose z) fun b => p.table.run (adjust (z,b))

theorem exprChoose : Expr (ZMod 2) choose := by
  unfold choose
  certify_cost

theorem moveAdjust : Move (ZMod 2) adjust := by
  unfold adjust
  certify_cost

theorem checkedTable (p : Outer.Backend) : Checked (ZMod 2) (table p) :=
  .bind exprChoose (.input moveAdjust p.table.checked)

def wrap (p : Outer.Backend) : Outer.Backend where
  table := ⟨table p,checkedTable p⟩
  probe := p.probe
  next := p.next

theorem choose_spec (n ℓ : ℕ) (s : Outer.Board) (eq : s.1.1 = n) :
    (choose (Outer.params n ℓ,s)).1 = limit n ℓ ∧ (choose (Outer.params n ℓ,s)).2 ≤ 8 := by
  have len : (Outer.params n ℓ).1 = ℓ := rfl
  have quota : (Outer.params n ℓ).2.1 = Policy.limit n ℓ := rfl
  simp only [choose,eq,len,quota,Cost.branch,Cost.bind,Cost.eq,Cost.mul,Cost.div,Cost.le,
    ret,limit,third,pow_two,decide_eq_true_eq]
  split_ifs <;> omega

theorem table_spec (p : Outer.Backend) (n ℓ : ℕ) (s : Outer.Board) (eq : s.1.1 = n) :
    let z := (wrap p).table.run (Outer.params n ℓ,s)
    let y := p.table.run (params n ℓ,s)
    z.1 = y.1 ∧ z.2 ≤ y.2 + 9 := by
  obtain ⟨h,b⟩ := choose_spec n ℓ s eq
  have arg : adjust ((Outer.params n ℓ,s),limit n ℓ) = (params n ℓ,s) := rfl
  simp only [wrap,table,Cost.bind,h,arg]
  exact ⟨trivial,by omega⟩

end GMP.Capped
