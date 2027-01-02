import NR15.Tier.WireCompile

/-! Elimination of the wires. Index the inner tips and the outer
ends by the same numerical directory, in their physical orientation.
The tip-by-outer block is invertible because the mandatory block is. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Wire
open NR53 NR53.Phys NR53.Skew NR53.Wedge Classical Matrix Finset

variable {F I V E : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  [Fintype E] {h : ℕ}
variable (Z : FieldBook F I E V) (d : Fin h ≃ E)

structure Simple (Z : FieldBook F I E V) : Prop where
  alt : Alt Z.mat
  clear : ∀ e f, Z.mat (Z.names.extra e true) (Z.names.extra f true) = 0
  regular : Z.keepAt ∅

def outer (i : Fin h) := Z.names.extra (d i) false
def tip (i : Fin h) := Z.names.extra (d i) true
def system := Z.mat.submatrix (tip Z d) (outer Z d)
def right := -(Z.mat.submatrix (tip Z d) Z.names.first)

theorem tip_inj : Function.Injective (tip Z d) := by
  intro i j e
  simpa [tip,Names.extra] using e

theorem split_sum (v : V → F) :
    ∑ x, v x =
      (∑ i, v (Z.names.first i)) + ∑ i, v (outer Z d i) + ∑ i, v (tip Z d i) := by
  rw [← Z.names.sum_comp,Fintype.sum_sum_type,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,sum_add_distrib,Names.first,outer,tip,Names.extra]
  rw [← d.sum_comp (fun e => v (Z.names (.inr (e,true)))),
    ← d.sum_comp (fun e => v (Z.names (.inr (e,false))))]
  abel

variable {Z} (b : Simple Z)
include b

theorem Simple.nonsingular : Regular (system Z d) := by
  rw [regular_iff,← Matrix.isUnit_transpose,← regular_iff]
  intro x y
  let v := embed (tip Z d) x
  have n : v = 0 := by
    apply b.regular
    · intro i z
      apply embed_out (f:=tip Z d)
      intro j e
      rw [e] at z
      exact z (Z.names.keep_extra ∅ (d j) true)
    intro i e
    change Z.mat i ⬝ᵥ embed (tip Z d) x = _
    rw [dot_embed]
    obtain ⟨i|⟨q,u⟩,rfl⟩ := Z.names.surjective i
    · exact False.elim ((Z.names.keep_first ∅ i).mp e)
    obtain ⟨i,rfl⟩ := d.surjective q
    cases u
    · have a : Z.mat (outer Z d i) ∘ tip Z d = -((system Z d)ᵀ i) :=
        funext fun j => b.alt.entry _ _
      change (Z.mat (outer Z d i) ∘ tip Z d) ⬝ᵥ x = _
      rw [a,neg_dotProduct]
      change -((system Z d)ᵀ *ᵥ x) i = 0
      rw [y,Pi.zero_apply,neg_zero]
    apply sum_eq_zero
    exact fun j _ => mul_eq_zero_of_left (b.clear (d i) (d j)) _
  exact funext fun i => (embed_at (tip_inj Z d) x i).symm.trans (congrFun n (tip Z d i))

omit b
variable (Z)
def Clean (x : V → F) :=
  (∀ e, x (Z.names.extra e true) = 0) ∧ (∀ e, (Z.mat *ᵥ x) (Z.names.extra e true) = 0)

theorem clean_iff {x : V → F} (p : ∀ e, x (Z.names.extra e true) = 0) :
    Clean Z x ↔ system Z d *ᵥ (x ∘ outer Z d) = right Z d *ᵥ (x ∘ Z.names.first) := by
  have e (i : Fin h) : (Z.mat *ᵥ x) (tip Z d i) =
      (system Z d *ᵥ (x ∘ outer Z d)) i - (right Z d *ᵥ (x ∘ Z.names.first)) i := by
    unfold right
    rw [neg_mulVec,Pi.neg_apply,sub_neg_eq_add,add_comm]
    change (∑ k, Z.mat (tip Z d i) k * x k) = _
    rw [split_sum Z d]
    have t : (∑ k, Z.mat (tip Z d i) (tip Z d k) * x (tip Z d k)) = 0 := by
      simp [tip,p]
    rw [t,add_zero]
    rfl
  constructor
  · intro q
    exact funext fun i => sub_eq_zero.mp ((e i).symm.trans (q.2 _))
  intro q
  refine ⟨p,fun k => ?_⟩
  obtain ⟨i,rfl⟩ := d.surjective k
  exact (e i).trans (sub_eq_zero.mpr (congrFun q i))

variable {Z}
include b d in
theorem unique {x y : V → F} (r : Clean Z x) (s : Clean Z y)
    (p : x ∘ Z.names.first = y ∘ Z.names.first) : x = y := by
  have q := (clean_iff Z d r.1).mp r
  rw [p,← (clean_iff Z d s.1).mp s] at q
  have u := (b.nonsingular d).inject q
  funext i
  obtain ⟨i|⟨e,m⟩,rfl⟩ := Z.names.surjective i
  · exact congrFun p i
  cases m
  · obtain ⟨k,rfl⟩ := d.surjective e
    exact congrFun u k
  exact (r.1 _).trans (s.1 _).symm

end NR15.Tier.Wire
