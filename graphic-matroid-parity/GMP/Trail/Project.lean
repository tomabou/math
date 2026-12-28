import GMP.Trail.Clipped

/-!
# Two consecutive prefix searches give the equal-level projection

Both searches use the same library. The second one keeps the
name returned by the first one.
-/

namespace GMP.Trail

open GMP.Cost GMP.Graphic GMP.Near.Fixed

variable {C i j k a b N : ℕ} {f : ℕ → ℕ} {l u v : List ℕ}

open GMP.Search GMP.Panels.Ancestry

variable {p : Bank} {d : Atlas} {z : Index}

variable {s : Source} {L : Library}

abbrev Extract := Library × ℕ × ℕ × ℕ

def point (x : Extract) : Run (Library × ℕ) :=
  Cost.bind (range_code.run (x.1,x.2.2)) fun q =>
  seek (x.1,x.2.1,q)

theorem point_checked : Checked Bit point := by certify_cost [range_code.check,seek_checked]

theorem point_eq (L : Library) (i j f : ℕ) :
    point (L,i,j,f) = ((L,endpoint L i j f),
      (range_code.run (L,j,f)).2 + (seek (L,i,window L j f)).2+1) := by
  simp only [point,Cost.bind,range_code.value,rangeAt,seek_eq,endpoint]

theorem point_price :
    ∃ c, ∀ L i j f, (point (L,i,j,f)).2 ≤ c*(1+L.2.1) := by
  obtain ⟨c,sc⟩ := seek_cost
  obtain ⟨b,rate⟩ := range_code.bounded
  refine ⟨c+(b+1),fun L i j f => ?_⟩
  rw [point_eq,Nat.add_mul]
  have e := sc L i (window L j f)
  have d := rate (L,j,f)
  have h := Nat.le_mul_of_pos_right (b+1) (Nat.zero_lt_one.trans_le (Nat.le_add_right 1 L.2.1))
  dsimp only
  omega

def project (x : Extract) : Run (Library × ℕ × ℕ) :=
  Cost.bind (Cost.add x.2.2.2 1) fun f =>
  Cost.bind (Cost.frame point ((x.2.1,x.2.2.1,f),x)) fun y =>
  Cost.bind (Cost.frame point (y.2.2,y.2.1,y.1)) fun z =>
  ret (z.2.1,z.1,z.2.2)

theorem project_checked : Checked Bit project := by certify_cost [point_checked]

theorem project_eq (L : Library) (i j f : ℕ) :
    project (L,i,j,f) = ((L,endpoint L i j f,endpoint L i j (f+1)),
      (point (L,i,j,f)).2+(point (L,i,j,f+1)).2+4) := by
  simp only [project,Cost.bind,Cost.add,Cost.frame,point_eq,ret]
  exact Prod.ext rfl (by dsimp; omega)

theorem project_price :
    ∃ c, ∀ L i j f, (project (L,i,j,f)).2 ≤ c*(1+L.2.1) := by
  obtain ⟨c,sc⟩ := point_price
  refine ⟨c+c+4,fun L i j f => ?_⟩
  rw [project_eq,Nat.add_mul,Nat.add_mul]
  have e := sc L i j f
  have d := sc L i j (f+1)
  dsimp only
  omega

end GMP.Trail
