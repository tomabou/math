import GMP.Trail.Mark

/-!
# The terminal label and a prescribed cut
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

open GMP.Search GMP.Panels.Ancestry

variable {p : Bank} {d : Atlas} {z : Index}

variable {s : Source} {L : Library}

def isIn (x : Question) : Bool :=
  let c := cut x.1.1.2.2 x.2.2
  let r := (slot x.1.2.2.1 x.2.1).2.2.2
  decide (c.start ≤ r) && decide (r < c.stop)

def in_code : Formula Bit isIn := by fixed_formula

def outside (x : Question) : Run (Library × Bit) :=
  Cost.bind (Cost.frame seek (x.2.2,x.1,x.2.1,depth 1)) fun y =>
  branch (in_code.run (y.2.1,y.2.2,y.1)) (fun _ => ret (y.2.1,0)) (fun _ => ret (y.2.1,1))

theorem outside_checked : Checked Bit outside := by
  unfold outside depth
  certify_cost [seek_checked,in_code.check]

def endId (L : Library) (i : ℕ) := reaches L.2 (depth 1) i

theorem outside_eq (L : Library) (i j : ℕ) :
    outside (L,i,j) =
      ((L,if isIn (L,endId L i,j) then 0 else 1),
       (seek (L,i,depth 1)).2+(in_code.run (L,endId L i,j)).2+2) := by
  simp only [outside,Cost.bind,Cost.frame,seek_eq,branch,in_code.value,endId]
  by_cases e : isIn (L,reaches L.2 (depth 1) i,j) = true <;>
    simp only [e,↓reduceIte,ret,add_zero] <;> exact Prod.ext rfl (by dsimp; omega)

theorem outside_price :
    ∃ c, ∀ L i j, (outside (L,i,j)).2 ≤ c*(1+L.2.1) := by
  obtain ⟨c,sc⟩ := seek_cost
  obtain ⟨b,rate⟩ := in_code.bounded
  refine ⟨c+(b+2),fun L i j => ?_⟩
  rw [outside_eq,Nat.add_mul]
  have e := sc L i (depth 1)
  have d := rate (L,endId L i,j)
  have h := Nat.le_mul_of_pos_right (b+2) (Nat.zero_lt_one.trans_le (Nat.le_add_right 1 L.2.1))
  dsimp only
  omega

end GMP.Trail
