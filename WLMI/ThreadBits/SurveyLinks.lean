import WLMI.ThreadBits.SurveyEasy

/-! # Transport from the field-labelled shadow of an execution to its actual handles -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


def move {A B : Type} (f : A → Value B) : Value A → Value B :=
  Value.rec (motive_1:=fun _ => Value B) (motive_2:=fun _ => List (Value B))
    .unit .nat .int .bit .real f (fun _ _ => Value.prod) .empty
    (fun _ => Value.full) (fun _ => Value.left) (fun _ => Value.right)
    (fun _ => Value.stack) (fun _ => Value.array) [] (fun _ _ => List.cons)

theorem move_stack {A B : Type} (f : A → Value B) (xs : List (Value A)) :
    move f (.stack xs) = .stack (xs.map (move f)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    exact congrArg (fun u => Value.stack (move f a :: u.items)) ih

def convert (C : Machine K) (I : Link X X') : Link X X' :=
  ⟨I.rel,fun x => move C.link.repr (I.repr (K:=K) x)⟩

def shadow (C : Machine K) := Twin.base C.link.rel

theorem convert_base (C : Machine K) : convert C (shadow C) = C.link := by
  unfold convert shadow Twin.base
  simp only [Twin.includeScalar_self]
  rfl

theorem convert_opt (C : Machine K) (I : Link X X') :
    convert C (Twin.opt I) = Twin.opt (convert C I) := by
  unfold convert Twin.opt
  congr 1
  funext _ x; cases x <;> rfl

theorem convert_sum (C : Machine K) (I : Link X X') (J : Link Y Y') :
    convert C (Twin.sum I J) = Twin.sum (convert C I) (convert C J) := by
  unfold convert Twin.sum
  congr 1
  funext _ x; cases x <;> rfl

theorem convert_stack (C : Machine K) (I : Link X X') :
    convert C (Twin.stack I) = Twin.stack (convert C I) := by
  unfold convert Twin.stack
  congr 1
  funext _ x
  rw [move_stack,List.map_map]
  rfl

theorem convert_pair (C : Machine K) (I : Link X X') (J : Link Y Y') :
    convert C (Twin.pair I J) = Twin.pair (convert C I) (convert C J) := rfl

theorem convert_vec (C : Machine K) (I : Link X X') :
    convert C (Twin.vec (Fin n) I) = Twin.vec (Fin n) (convert C I) := rfl

theorem convert_colors (C : Machine K) (I : Link X X') :
    convert C (Twin.vec (Fin n × Bool) I) = Twin.vec (Fin n × Bool) (convert C I) := rfl

theorem convert_atom {f : X → Y} {g : X' → Y'} {a : Atom K f} {a' : Atom K g}
    (h : Twin.Atomic (shadow C) I J a a') :
    Twin.Atomic C.link (convert C I) (convert C J) a a' := by
  cases h <;> (try simp only [convert_pair,convert_base,convert_stack,convert_opt,convert_sum,
    convert_colors,convert_vec]) <;> constructor

theorem convert_program (h : Program (shadow C) I J p q) :
    Program C.link (convert C I) (convert C J) p q := by
  induction h with
  | atom h => exact .atom (convert_atom h)
  | seq _ _ ha hb => exact .seq ha hb
  | pair _ _ ha hb => exact .pair ha hb
  | branch _ _ _ ha hb hc => exact .branch ha hb hc
  | option _ _ _ ha hb hc => rw [convert_opt] at ha; exact .option ha hb hc
  | sum _ _ _ ha hb hc => rw [convert_sum] at ha; exact .sum ha hb hc
  | table _ _ ha => rw [convert_vec]; exact .table _ ha
  | stream _ _ _ ha hb => rw [convert_vec]; exact .stream _ ha hb
  | fold _ _ _ ha hb => exact .fold _ ha hb
  | repeatUntil _ _ _ ha hb =>
    rw [convert_sum] at hb; rw [convert_opt]; exact .repeatUntil _ ha hb
  | unwind _ _ _ ha hb hc =>
    rw [convert_stack] at ha
    simp only [convert_pair,convert_stack] at hc
    exact .unwind ha hb hc
  | alarm _ _ ha => rw [convert_opt]; exact .alarm _ ha

end WLMI.ThreadBits.Scanning
