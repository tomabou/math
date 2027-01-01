import WLMI.Extension.RollTrial
import WLMI.Height.Binary

/-!
# The actual coordinate implementation on every rational ticket

The basis witnessing the size bound is the same power basis used to
instantiate the semantics of the companion matrix. No probabilistic
hypothesis occurs in this file.
-/
noncomputable section
namespace WLMI.Uniform.Rational
open Scalar Height Gauss Model

variable {n b t u : ℕ} {ι α : Type}
variable (c : Uniform.Ticket (n+1))

def words (i : Fin (n+1)) : ℕ := (c i).val

theorem small (i : Fin (n+1)) : words c i < 2^(3*(n+1)) := (c i).isLt

local instance irreducible : Fact (Irreducible (Equation.rational (words c))) :=
  ⟨Equation.irreducible (words c) (Nat.succ_pos n)⟩

abbrev NumberField := Height.Ticket.FieldOf (words c)

def generator : Generator ℚ (NumberField c) c :=
  let h := Equation.has_basis (words c) (Nat.succ_pos n)
  ⟨Height.Ticket.root (words c),h.choose,h.choose_spec.1,h.choose_spec.2⟩

theorem simulation (R : Rect ℚ (n+1) (n+1) t) (h : 2000*(n+1+1)^6+t < u) :
    letI := fieldVecDec (generator c).b
    Param.Spec (L:=FieldVec (generator c).b) (dynamic R) u (companion ℚ c) :=
  (generator c).dynamic_spec R h

theorem coordinates (A : Matrix ι α (FieldVec (generator c).b))
    (i : ι) (j : α) (k : Fin (n+1)) :
    load (A i j) k = Height.Ticket.coordinates (words c)
      (A.map (restore (generator c).b)) k (i,j) := by
  rw [load_def]
  rfl

theorem load_height {A : Matrix ι α (FieldVec (generator c).b)}
    (h : Table (Height.Ticket.gauge (words c) (small c))
      (A.map (restore (generator c).b)) b)
    (i : ι) (j : α) (k : Fin (n+1)) :
    WeightBits.Height (load (A i j) k)
      ((n+1)*(b+n*(3*(n+1)+2+1)+(n+1))) := by
  rw [coordinates]
  exact Height.Ticket.coordHeight (words c) (small c) h i j k

theorem equation_on_roll (z : Roll (n+1)) :
    ((equationCode (K:=ℚ) (n+1)).program.run z).1 =
      action (generator (ticket (n+1) z)).root :=
  ((equationCode (K:=ℚ) (n+1)).spec z).1.trans
    (generator (ticket (n+1) z)).companion_eq

end WLMI.Uniform.Rational
