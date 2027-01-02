import NR15.Tier.SyPick
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Solo
open NR53 Classical
variable {F : Type} [Field F] {l m n k i j t d e b : ℕ}
  {x y : F} {u v a z : F × F} {p q : ℤ}
variable {A : ArrayIn F} {s s' : State F} {r r' : Arc F} {g h : Mode F}

def total (r : Arc F) (k d : ℕ) : Arc F := (r.1+d-↑(k*d),r.2)
def shear (r v : Arc F) (x : F) : Arc F := (r.1,tweak r.2 v.2 x)
def first (g : Mode F) : ℕ := if g.1 = 0 then 1 else if g.1 = 1 then 2 else 0
def last (g : Mode F) : ℕ := if g.1 = 0 then 1 else if g.1 = 1 then 0 else 2

def rolled (s : State F) (g : Mode F) := shear (right s) (left s) g.2
def expires (s : State F) (g : Mode F) :=
  g.1 = 1 ∧ 0 < (coil s).1

def opens (s : State F) (g : Mode F) (d : ℕ) :=
  expires s g ∧ d = (coil s).1

def rolledBack (s : State F) (g : Mode F) (d : ℕ) :=
  if opens s g d then shear (rolled s g) (left s) (-(coil s).2)
  else rolled s g

def carry (s : State F) (g : Mode F) (d : ℕ) : Coil F :=
  if g.1 = 0 then coil s else
  if g.1 = 1 then (if d < (coil s).1 then ((coil s).1-d,(coil s).2) else (0,0))
  else if g.2 ≠ 0 then (d,g.2)
  else if (coil s).1 = 0 then (0,0)
  else ((coil s).1+d,(coil s).2)

def step (s : State F) (g : Mode F) (d : ℕ) : State F :=
  (time s+d,total (left s) (first g) d,total (rolledBack s g d) (last g) d,carry s g d)

def after (g : Mode F) : Mode F := (g.1,0)

@[simp] theorem step_time : time (step s g d) = time s + d := rfl
@[simp] theorem step_left : left (step s g d) = total (left s) (first g) d := rfl
@[simp] theorem step_right : right (step s g d) = total (rolledBack s g d) (last g) d := rfl
@[simp] theorem step_coil : coil (step s g d) = carry s g d := rfl

theorem total_slack (a r : Arc F) (t k d : ℕ) :
    slack a (total r k d) (t+d) = slack a r t - ↑(k*d) := by
  unfold total slack
  dsimp only
  omega

theorem total_comp (r : Arc F) (k d e : ℕ) :
    total (total r k d) k e = total r k (d+e) := by
  rw [total,total,total,Nat.mul_add]
  congr 1
  dsimp
  omega

@[simp] theorem shear_zero (r r' : Arc F) : shear r r' 0 = r := by simp [shear]

theorem shear_total (r r' : Arc F) (x : F) (k l d : ℕ) :
    shear (total r k d) (total r' l d) x = total (shear r r' x) k d := rfl

end NR15.Solo
