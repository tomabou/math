import NR53.UnionStep
import NR53.TapeFold

/-! Contract precisely the classes represented in a list. Duplicate
members, if any, leave the partition unchanged. -/
set_option autoImplicit false
namespace NR53.Union
open Finset
variable {V : Type} [DecidableEq V] [Fintype V] {e : V → ℕ} {b : V → V}
  {x y v : V}
variable {h : Links} {i j l n : ℕ}

def inside (b : V → V) (p : List V) (v : V) := p.any (fun y => b v == b y)
def contract (b : V → V) (x : V) (p : List V) (v : V) :=
  if inside b p v then b x else b v

def many (h : Links) (n i : ℕ) (p : Ids) := Tape.fold (fun z j => merge z n i j) h p

omit [Fintype V] in
theorem contract_snoc (b : V → V) (x : V) (p : List V) (y : V) :
    contract b x (p ++ [y]) = join (contract b x p) x y := by
  funext v
  have f : b v = b y → inside b p v = inside b p y := by
    intro g; simp only [inside,g]
  have s : inside b (p ++ [y]) v = (inside b p v || (b v == b y)) := by
    simp [inside]
  simp only [join,contract,s,Bool.or_eq_true,beq_iff_eq]
  split_ifs <;> grind

theorem Represents.many (g : Represents e b h) (le : logFactor (Fintype.card V) ≤ n)
    (x : V) (p : List V) : Represents e (contract b x p) (Union.many h n (e x) (Tape.raw e p)) := by
  induction p using List.reverseRecOn with
  | nil =>
    have eq : contract b x [] = b := by ext; simp [contract,inside]
    rw [eq]
    exact g
  | append_singleton p y ih =>
    rw [contract_snoc,← Tape.push_raw,Union.many,Tape.fold_push]
    exact ih.merge le x y

end NR53.Union
