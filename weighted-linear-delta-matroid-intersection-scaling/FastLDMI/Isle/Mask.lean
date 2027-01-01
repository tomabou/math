import FastLDMI.Isle.Agree

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Isle
open Arbor Polar Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K}

def inside (C : Finset V) := fun i => i ∈ C

def cut (C : Finset V) (M : Matrix V V K) :=
  Matrix.of fun i j => if i ∈ C ∧ j ∈ C then M i j else 0

def pad (C : Finset V) (m : V → V) (i : V) := if i ∈ C then m i else i

def subproblem (C : Finset V) (P : Input V K) : Input V K :=
  ⟨pad C P.mate,P.pay,cut C P.mat⟩

def diagonal (C : Finset V) (L : Matrix V V K) :=
  Matrix.of fun i j => if i ∈ C ∧ j ∈ C then L i j else (1 : Matrix V V K) i j

def expand (C : Finset V) (x : Store V K) : Store V K :=
  ⟨⟨pad C x.m,x.q,cut C x.B⟩,fun i => if i ∈ C then x.nodes i else .point⟩

theorem agreement (C : Finset V) (P : Input V K) :
    Same (inside C) P (subproblem C P) :=
  ⟨fun _ a => if_pos a,fun _ _ => rfl,fun _ _ a b => if_pos ⟨a,b⟩⟩

theorem alt (a : Alt P.mat) (C : Finset V) : Alt (subproblem C P).mat := by
  constructor
  · intro i; simp [subproblem,cut,a.diag]
  intro i j
  simp only [subproblem,cut,of_apply,and_comm (a:=j ∈ C)]
  split
  · exact a.skew i j
  · rw [neg_zero]

theorem cut_sub (s : Span (inside C) e) (M : Matrix V V K) :
    (cut C M).submatrix e e = M.submatrix e e :=
  Matrix.ext fun _ _ => if_pos ⟨s.mem _,s.mem _⟩

theorem diag_sub (s : Span (inside C) e) (M : Matrix V V K) :
    (diagonal C M).submatrix e e = M.submatrix e e :=
  Matrix.ext fun _ _ => if_pos ⟨s.mem _,s.mem _⟩

theorem pad_sub (s : Span (inside C) e) (m : V → V) : pad C m ∘ e = m ∘ e :=
  funext fun _ => if_pos (s.mem _)

theorem border (C : Finset V) (M : Matrix V V K) : Borderless (inside C) (diagonal C M) := by
  intro i j n
  by_cases g : i = j
  · rw [g]
  by_cases b : i ∈ C ∧ j ∈ C
  · exact iff_of_true b.1 b.2
  exact (n (by simp [diagonal,b,Matrix.one_apply,g])).elim

/-- Outside the subproblem the whole exterior row vanishes, even
after replacing the basis by any other basis respecting the cut. -/
theorem no_contact {m : V → V} (b : Borderless (inside C) L) (o : i ∉ C ∨ j ∉ C) :
    exterior m L (cut C M) i j = 0 := by
  rw [exterior,of_apply]
  split
  · rfl
  rw [Table.inBasis,Matrix.mul_apply]
  apply sum_eq_zero; intro k _
  by_cases z : L⁻¹ k j = 0
  · rw [z,mul_zero]
  apply mul_eq_zero_of_left
  rw [Matrix.mul_apply]
  apply sum_eq_zero; intro r _
  rw [transpose_apply,neg_apply,cut,of_apply]
  split
  · rename_i p
    have h : i ∉ C := o.resolve_right (not_not.mpr ((b.inv z).mp p.2))
    have e : L⁻¹ r i = 0 := by by_contra y; exact h ((b.inv y).mp p.1)
    rw [e,zero_mul]
  · simp


end
end FastLDMI.Isle
