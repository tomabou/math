import FastLDMI.Star.Optional

/-!
# A source and a probe with duplicated hubs

For each arm one copy of its hub is made. All copies have identical
contacts. The map combining coordinates adds copies and is only used
to prove the relation between the two tests.
-/
open LDMI Finset Matrix Sum
open scoped Matrix
namespace FastLDMI.Star
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]

abbrev Points (V : Type) := Axes Bool V

def pointer (hub : V → V) : V ⊕ V → V := Sum.elim hub id

def target (c u : V → F) (b : Bool) : V → F := if b then u else c

def duplicate (hub : V → V) (B : Square V F) (c u : V → F) : Mat (Points V) F
  | inl _,inl _ => 0
  | inl b,inr j => target c u b (pointer hub j)
  | inr i,inl b => -(target c u b (pointer hub i))
  | inr i,inr j => -B (pointer hub i) (pointer hub j)

omit [Fintype V] [DecidableEq V] in
theorem duplicate_alt (hub : V → V) {B : Square V F} (a : Alt B) (c u : V → F) :
    Alt (duplicate hub B c u) := by
  constructor
  · rintro (i|i) <;> simp [duplicate,a.diag]
  · rintro (i|i) (j|j) <;> simp [duplicate]
    rw [a.skew]
    simp

def combine (hub : V → V) (x : Points V → F) : V → F :=
  ∑ i : V ⊕ V, x (inr i) • unitVec F (pointer hub i)

def combo (c u : V → F) (x : Points V → F) := x (inl false) • c + x (inl true) • u

variable (hub : V → V) (B : Square V F) (c u : V → F) (x : Points V → F)

theorem dot_combine (v : V → F) :
    v ⬝ᵥ combine hub x = ∑ i : V ⊕ V, v (pointer hub i) * x (inr i) := by
  rw [combine,dotProduct_sum]
  exact sum_congr rfl fun _ _ => by rw [dotProduct_smul,dot_unit,smul_eq_mul,mul_comm]

theorem terminal (z : V → F) (b : Bool) :
    mv (shifted (duplicate hub B c u) univ z) x (inl b) = target c u b ⬝ᵥ combine hub x := by
  rw [mv,Fintype.sum_sum_type,dot_combine]
  simp [shifted,extra,duplicate]


theorem interior (z : V → F) (i : V ⊕ V) :
    mv (shifted (duplicate hub B c u) univ z) x (inr i) =
      (∑ j, extra univ z (inr i : Points V) j * x j) -
      (combo c u x + B *ᵥ combine hub x) (pointer hub i) := by
  have eq : (B *ᵥ combine hub x) (pointer hub i) = _ :=
    dot_combine hub x (B (pointer hub i))
  rw [mv,show (∑ j, shifted (duplicate hub B c u) univ z (inr i) j * x j) =
      (∑ j, duplicate hub B c u (inr i) j * x j) +
      ∑ j, extra univ z (inr i : Points V) j * x j by simp [shifted,add_mul,sum_add_distrib],
      Fintype.sum_sum_type,Fintype.sum_bool,Pi.add_apply,eq]
  simp only [duplicate,target,if_true,Bool.false_eq_true,if_false,neg_mul,sum_neg_distrib,
    combo,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem extra_h (z : V → F) (i : V) :
    ∑ j, extra univ z (inr (inl i) : Points V) j * x j = z i * x (inr (inr i)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [extra,ite_mul]

theorem extra_u (z : V → F) (i : V) :
    ∑ j, extra univ z (inr (inr i) : Points V) j * x j = -z i * x (inr (inl i)) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [extra,ite_mul]

theorem combine_arms (z v : V → F)
    (powers : ∀ i, x (inr (inl i)) = -(z i * v i))
    (arms : ∀ i, x (inr (inr i)) = z i * v (hub i)) :
    combine hub x = pencil hub z *ᵥ v := by
  rw [combine,Fintype.sum_sum_type,← sum_add_distrib,pencil_vec]
  refine sum_congr rfl fun i _ => ?_
  rw [powers,arms,J_vec,smul_sub,smul_smul,smul_smul,neg_smul,sub_eq_add_neg,add_comm]
  rfl

end FastLDMI.Star
