import GMP.Near.Micro.Guide

/-!
# A scalar header followed by an exhaustive table
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {X Y Z : Type} {r : X → ℕ} {h : X → Y}
    {w n : Y → ℕ} {f : Y × ℕ → Z}

def staged (d : Z) (header : Code r h) (num : Code w n)
    (entry : Code (fun v : Y × ℕ => w v.1) f) :=
  Fixed.stage header.run (fun y => enumerate d num entry y.2)

theorem checkedStaged (s : Scalar Bit Z) (d : Z) (header : Code r h) (num : Code w n)
    (entry : Code (fun v : Y × ℕ => w v.1) f) :
    Checked Bit (fun z => keep z (staged d header num entry z)) :=
  Fixed.checkedStage header.checked (Fixed.checkedRight (checkedEnumerate s d num entry))

theorem staged_spec (d : Z) (header : Code r h) (num : Code w n)
    (entry : Code (fun v : Y × ℕ => w v.1) f) (le : ∀ x, w (h x) ≤ r x) :
    ∃ c k, ∀ x, let z := staged d header num entry x
    z.1.1 = h x ∧ Table (n (h x)) (fun i => f (h x,i)) z.1.2 ∧
    z.2 ≤ c*(r x+1)^k*(n (h x)+1) := by
  obtain ⟨C,D,all⟩ := enumerate_spec d num entry
  have price : Poly w (fun y => C*(w y+1)^D) := ⟨C,D,fun _ => le_rfl⟩
  obtain ⟨A,B,pay⟩ := (header.time.add (price.change h le)).plus 1
  refine ⟨A,B,?_⟩
  intro x
  obtain ⟨tab,time⟩ := all (h x)
  simp only [staged,Fixed.stage,Cost.bind,header.value,keep]
  refine ⟨trivial,tab,?_⟩
  have high := pay x
  dsimp only at high
  have mul := Nat.mul_le_mul_right (n (h x))
    (show C*(w (h x)+1)^D ≤ A*(r x+1)^B by omega)
  rw [Nat.mul_succ _ (n (h x))] at time ⊢
  omega

theorem Guide.generate_spec : ∃ c d, ∀ a, Built a (generate a).1 ∧
    (generate a).2 ≤ c*(a+1)^d*(capacity (header a)+1) := by
  obtain ⟨c,d,b⟩ := staged_spec 0 headerCode amount testCode (fun _ => le_rfl)
  refine ⟨c,d,?_⟩
  intro a
  obtain ⟨head,tab,time⟩ := b a
  exact ⟨⟨head,tab⟩,time⟩

end GMP.Near.Micro
