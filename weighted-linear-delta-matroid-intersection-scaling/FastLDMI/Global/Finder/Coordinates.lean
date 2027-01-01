import FastLDMI.Global.Finder.Prepare

/-! # Hiding the pivot coordinate preserves independence of ordered responses -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


def liftArm (k : V) (E : Matrix V V K) (x : V → K) := eraseHub k (x ᵥ* E)

variable {s : Slots V} {u : Record V K} {E : Matrix V V K} {i : V}

theorem lift_dot (k : V) (E : Matrix V V K) (r z : V → K) :
    r ⬝ᵥ liftArm k E z = E *ᵥ eraseHub k r ⬝ᵥ z := by
  rw [dot_mv,liftArm]
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : j = k
  · rw [e,eraseHub_at,eraseHub_at,mul_zero,zero_mul]
  rw [eraseHub,eraseHub,Function.update_of_ne e,Function.update_of_ne e]

theorem readback (s : Slots V) (k : V) (E : Matrix V V K)
    (u : Record V K) (i : V) (m : Supp s.usable (u.vector i)) (f : V → K)
    (orth : E *ᵥ f ⬝ᵥ u.vector i = 0)
    (y r : V → K) (p : ∀ j ∈ s.usable, E j ⬝ᵥ r = y j) (a : K) (e : (r + a • f) k = 0) :
    (r + a • f) ⬝ᵥ liftArm k E (u.vector i) = u.vector i ⬝ᵥ y := by
  rw [lift_dot,eraseHub,show Function.update (r + a • f) k 0 = r + a • f from
      by rw [← e,Function.update_eq_self],
    mulVec_add,mulVec_smul,add_dotProduct,smul_dotProduct,orth,smul_zero,add_zero,dotProduct_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases v : j ∈ s.usable
  · rw [show (E *ᵥ r) j = _ from p _ v]
  rw [m j v,zero_mul,zero_mul]

def extendRows (k : V) (E : Matrix V V K) (u : Record V K) : Matrix V V K :=
  Matrix.of fun i => if i = k then Star.unitVec K k else liftArm k E (u.vector i)

theorem extendRows_row (k : V) (E : Matrix V V K) (u : Record V K) (i : V) :
    extendRows k E u i = if i = k then Star.unitVec K k else liftArm k E (u.vector i) := rfl

theorem extend_good (w : Free E s.usable) (e : f k = 1)
    (p : u.Correct k s B (E *ᵥ f)) :
    Free (extendRows k E u) (insert k u.indices) := by
  intro z
  obtain ⟨y,t⟩ := p.free z
  obtain ⟨r,m⟩ := w y
  let a := -r k
  have d : (r + a • f) k = 0 := by simp [a,e]
  refine ⟨r + a • f + z k • Star.unitVec K k,fun i h => ?_⟩
  rw [extendRows_row,dotProduct_comm,add_dotProduct,smul_dotProduct,Star.unit_dot]
  split
  · rename_i q
    subst i
    rw [Star.dot_unit,d,Star.delta,if_pos rfl,smul_eq_mul,mul_one,zero_add]
  · rename_i q
    have v := (mem_insert.mp h).resolve_left q
    rw [readback s k E u i (p.supp _ v) f (p.orth i v) y r m a d,t _ v]
    simp [liftArm]

end
end FastLDMI.Global.Finder
