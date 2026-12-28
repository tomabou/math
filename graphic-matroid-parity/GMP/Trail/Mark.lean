import GMP.Trail.Seek
import GMP.Trail.Follow

/-!
# Exact path membership in logarithmic time

To test position x find its first raw name and hence its
distance from the sentinel. Look up the label at the same
remaining distance on the queried path. If x has no first name
it cannot occur, and even this case needs no special oracle.
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

open GMP.Search GMP.Panels.Ancestry

variable {p : Bank} {d : Atlas} {z : Index}

variable {s : Source} {L : Library}

abbrev Question := Library × ℕ × ℕ

def matchLabel (x : Question) : Run Bit :=
  Cost.bind (Cost.read x.1.2.2.1 x.2.1 (0,0,0,0)) fun u =>
  branch (Cost.eq u.1 x.2.2) (fun _ => ret 1) (fun _ => ret 0)

theorem matching_expr : Expr Bit matchLabel := by certify_cost

theorem match_eq (L : Library) (i j : ℕ) :
    matchLabel (L,i,j) = ((if position L i = j then 1 else 0),4) := by
  by_cases a : position L i = j <;>
    simp [position,slot] at a <;>
    simp [matchLabel,Cost.bind,Cost.read,branch,Cost.eq,position,slot,a,ret]

def mark (x : Question) : Run (Library × Bit) :=
  Cost.bind (depth_code.run (x.1,x.2.2)) fun q =>
  Cost.bind (Cost.frame seek (x.2.2,x.1,x.2.1,q)) fun y =>
  Cost.bind (matchLabel (y.2.1,y.2.2,y.1)) fun b =>
  ret (y.2.1,b)

theorem mark_checked : Checked Bit mark := by
  certify_cost [depth_code.check,seek_checked,matching_expr]

def answer (L : Library) (i j : ℕ) : Bit :=
  if position L (reaches L.2 (boundDepth (L,j)) i) = j then 1 else 0

theorem mark_eq (L : Library) (i j : ℕ) :
    mark (L,i,j) = ((L,answer L i j),
      (depth_code.run (L,j)).2 + (seek (L,i,boundDepth (L,j))).2 + 7) := by
  simp only [mark,Cost.bind,depth_code.value,Cost.frame,seek_eq,match_eq,ret,answer]
  exact Prod.ext rfl (by dsimp; omega)

theorem mark_price :
    ∃ c, ∀ L i j, (mark (L,i,j)).2 ≤ c*(1+L.2.1) := by
  obtain ⟨c,sc⟩ := seek_cost
  obtain ⟨b,rate⟩ := depth_code.bounded
  refine ⟨c+(b+7),fun L i j => ?_⟩
  rw [mark_eq,Nat.add_mul]
  have e := sc L i (boundDepth (L,j))
  have d := rate (L,j)
  have h := Nat.le_mul_of_pos_right (b+7) (Nat.zero_lt_one.trans_le (Nat.le_add_right 1 L.2.1))
  dsimp only
  omega

end GMP.Trail
