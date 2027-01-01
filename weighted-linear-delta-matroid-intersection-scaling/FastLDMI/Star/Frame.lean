import FastLDMI.Star.Invariance

/-!
# A proposed partition into inactive, hub-only and hyperplane blocks

The partition may be finer than the components used in the existence
proof. Only its input and output subspaces matter.
-/
open Matrix LDMI Finset
open scoped Matrix
namespace FastLDMI.Star

inductive Kind where
  | off
  | pin
  | full
  deriving DecidableEq, Repr

structure Frame {V : Type} (hub : V → V) where
  tag : V → V
  kind : V → Kind
  group : ∀ i, tag (hub i) = tag i

namespace Frame
variable {V F : Type} [Fintype V] [DecidableEq V] [Field F]
  {hub : V → V} {B : Square V F} {u v : V → F} {i j : V}
  (p : Frame hub)

def mode (i : V) := p.kind (p.tag i)

omit [Fintype V] [DecidableEq V] in
theorem same (h : p.tag i = p.tag j) : p.mode i = p.mode j := congrArg p.kind h

def cut (i : V) (v : V → F) (j : V) := if p.tag j = p.tag i then v j else 0

omit [Fintype V] in
@[simp] theorem cut_self (i : V) (v : V → F) : p.cut i v i = v i := if_pos rfl

omit [Fintype V] in
theorem cut_eq : p.cut i u = p.cut i v ↔ ∀ j, p.tag j = p.tag i → u j = v j := by
  refine ⟨fun h j g => ?_,fun h => ?_⟩
  · simpa [cut,g] using congrFun h j
  · ext j; simp only [cut]; split; apply h; assumption; rfl

omit [Fintype V] in
@[simp] theorem cut_zero (i : V) : p.cut i (0 : V → F) = 0 := by ext; simp [cut]

omit [Fintype V] in
@[simp] theorem cut_cut (i : V) (v : V → F) : p.cut i (p.cut i v) = p.cut i v :=
  p.cut_eq.mpr fun _ h => if_pos h

omit [Fintype V] in
theorem cut_add (i : V) (u v : V → F) :
    p.cut i (u+v) = p.cut i u + p.cut i v := by
  ext j; simp [cut]; split <;> simp

omit [Fintype V] in
theorem cut_smul (i : V) (t : F) (v : V → F) :
    p.cut i (t • v) = t • p.cut i v := by
  ext j; simp [cut]

theorem cut_dot (i : V) (u v : V → F) : p.cut i u ⬝ᵥ v = u ⬝ᵥ p.cut i v := by
  apply sum_congr rfl
  intro j _
  simp only [cut]
  split <;> simp

theorem cut_pencil (z : V → F) (i : V) (v : V → F) :
    p.cut i (pencil hub z *ᵥ v) = pencil hub z *ᵥ p.cut i v := by
  have h (j : V) : p.cut i (J F hub j *ᵥ v) = J F hub j *ᵥ p.cut i v := by
    rw [J_vec,J_vec]
    ext k
    by_cases e : j = k
    · subst k; simp [cut,p.group]; split <;> simp
    by_cases f : hub j = k
    · subst k; simp [cut,p.group]; split <;> simp
    simp only [cut,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,delta,if_neg e,if_neg f,mul_zero,sub_zero,ite_self]
  have s (a : V → V → F) : p.cut i (∑ j, a j) = ∑ j, p.cut i (a j) := by
    ext j; simp only [cut,Finset.sum_apply]; split <;> simp
  simp only [pencil_vec,s,cut_smul,h]

def inside (A : Square V F) : Square V F := Matrix.of fun i j =>
  if p.tag j = p.tag i ∧ p.mode i = .full then A i j else 0

omit [Fintype V] in
theorem inside_alt (a : Alt B) : Alt (p.inside B) := by
  constructor
  · intro i; simp [inside,a.diag]
  · intro i j
    by_cases e : p.tag j = p.tag i
    · simp only [inside,Matrix.of_apply,p.same e,e,true_and]
      split <;> simp [a.skew i j]
    · simp [inside,e,Ne.symm e]

theorem inside_vec (i : V) (v : V → F) :
    (p.inside B *ᵥ v) i =
      if p.mode i = .full then (B *ᵥ p.cut i v) i else 0 := by
  by_cases k : p.mode i = .full
  · rw [if_pos k]
    apply sum_congr rfl
    intro j _
    simp [inside,cut,k]
  · simp [Matrix.mulVec,dotProduct,inside,k]

theorem inside_cut (i : V) (v : V → F) :
    p.inside B *ᵥ p.cut i v = p.cut i (p.inside B *ᵥ v) := by
  ext j
  rw [inside_vec,cut,inside_vec]
  by_cases e : p.tag j = p.tag i
  · have eq : p.cut j (p.cut i v) = p.cut j v := by ext k; simp [cut,e]; grind
    rw [if_pos e,eq]
  · have eq : p.cut j (p.cut i v) = 0 := by
      ext k; simp only [cut,Pi.zero_apply]; split_ifs <;> grind
    simp [eq,e]

end Frame
end FastLDMI.Star
