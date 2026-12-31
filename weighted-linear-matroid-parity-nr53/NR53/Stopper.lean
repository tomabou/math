import NR53.Relay
import NR53.TestPair
import NR53.RankTwo

/-! P.5. A local pivot can be represented by two forced axes.
The equivalence holds for every subset of the ordinary axes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew
open Matrix Finset
variable {F I V : Type} [Field F] [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]
  {A B C : Matrix I I F} {c d : I → F} {j : I} {S : Set I}

abbrev Extended (I : Type) := Option (Option I)

def oldAt (i : I) : Extended I := some (some i)

def requireBoth (S : Set I) : Set (Extended I) :=
  {v | ∀ i, v = oldAt i → i ∈ S}

def stopper (A : Matrix I I F) (c d : I → F) :=
  border (border A c) (cons 1 d)

omit [Field F] [Fintype I] [DecidableEq I] in
theorem oldAt_mem (i : I) : oldAt i ∈ requireBoth S ↔ i ∈ S := by
  simp [oldAt,requireBoth]

omit [DecidableEq I] in
theorem stopper_action (a b : F) (x : I → F) :
    stopper A c d *ᵥ cons a (cons b x) =
      cons (b + d ⬝ᵥ x) (cons (c ⬝ᵥ x - a) (A *ᵥ x - b • c - a • d)) := by
  rw [stopper,action,action,dot_cons,one_mul]
  apply funext
  rintro (_|(_|i))
  · rfl
  · change c ⬝ᵥ x - a * 1 = c ⬝ᵥ x - a
    rw [mul_one]
  · rfl

omit [DecidableEq I] in
theorem stopper_iff :
    NonsingularOn (stopper A c d) (requireBoth S) ↔ NonsingularOn (A + biv c d) S := by
  have right (x : I → F) :
      A *ᵥ x - (-(d ⬝ᵥ x)) • c - (c ⬝ᵥ x) • d = (A + biv c d) *ᵥ x := by
    rw [add_mulVec,biv_action,neg_smul,sub_neg_eq_add,add_sub_assoc]
  constructor
  · intro h x o q
    have u := h (cons (c ⬝ᵥ x) (cons (-(d ⬝ᵥ x)) x)) (by
      rintro (_|(_|i)) z
      · exact (z (by simp [requireBoth,oldAt])).elim
      · exact (z (by simp [requireBoth,oldAt])).elim
      · exact o i (fun g => z ((oldAt_mem _).2 g))) (by
      rw [stopper_action,right,neg_add_cancel,sub_self]
      rintro (_|(_|i)) z
      · rfl
      · rfl
      · exact q i ((oldAt_mem _).1 z))
    exact (cons_eq_zero.mp (cons_eq_zero.mp u).2).2
  · intro h z o q
    obtain ⟨a,v,rfl⟩ := split z
    obtain ⟨b,x,rfl⟩ := split v
    rw [stopper_action] at q
    have a' : c ⬝ᵥ x - a = 0 := q (some none) (by simp [requireBoth,oldAt])
    have b' : b + d ⬝ᵥ x = 0 := q none (by simp [requireBoth,oldAt])
    rw [← sub_eq_zero.mp a',eq_neg_of_add_eq_zero_left b'] at q ⊢
    rw [right] at q
    have e := h x (fun i y => o (oldAt i) (mt (oldAt_mem _).mp y))
      (fun i y => q (oldAt i) ((oldAt_mem _).mpr y))
    simp [e,cons_zero]

end NR53.Skew
