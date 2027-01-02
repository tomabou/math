import NR15.Contact.Compile
import NR15.Flag.Slide
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Contact

open NR53 NR53.Skew NR53.Wedge NR53.Wedge.Spin Matrix Finset NR15.Flag
variable {F : Type} [Field F] [DecidableEq F] {n m r w h k g : ℕ}
  {A C : Matrix (Fin n) (Fin n) F} {X : List (Fin n)} {s : Fin n → Bool}
  {Z : ℕ → Fin n → F} {π : Aux.Table F} {x : Flip.Request F} {i j : Fin n}
  {I : Type*} {δ : ℝ}

structure Room (b : Box F) (h g : ℕ) : Prop where
  pos : 0 < h
  size : 0 < total b
  enough : Flip.height (Flip.build (amend b)) ≤ total b
  tall : Flip.height (Flip.build (amend b)) ≤ h*h
  space : span b ≤ h*h
  flips : h + (Flip.build (amend b)).2.1.1 ≤ g

theorem Ready.room (b : Ready x π A C s Z X) (p : 0 < h)
    (u : 0 < n+Aux.width π) (v : 2 * (count s + Aux.height π) ≤ h*h)
    (r : h+(Flip.build x).2.1.1 ≤ g) : Room (x,π) h g := by
  have e : total (x,π) = n+Aux.width π := by simp [total,b.correct.src.size]
  have w := Flip.planned b.correct_input
  have z := extra_bound b.correct π
  exact ⟨p,e.symm ▸ u,w.sizes.1.trans e.ge,
    w.width.trans ((Nat.mul_le_mul_left 2 z).trans v),
    (span_eq b.correct π).le.trans (by omega),by rw [actual_count b.correct];exact r⟩

namespace Room
variable {b : Box F}
variable (q : Room b h g) (d : 0 < δ)
include q d

theorem base : (h:ℝ)*h*total b ≤ Panel.fee δ h g (total b) := by
  have l : (h:ℝ) ≤ g := Nat.cast_le.mpr ((Nat.le_add_right _ _).trans q.flips)
  have t : (1:ℝ) ≤ (h:ℝ)^δ := Real.one_le_rpow (Nat.one_le_cast.mpr q.pos) d.le
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (by positivity))
    (by positivity : 0 ≤ (total b:ℝ))).trans (le_mul_of_one_le_right (by positivity) t)

theorem length : (total b:ℝ) ≤ Panel.fee δ h g (total b) :=
  le_trans (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr q.pos) (Nat.one_le_cast.mpr q.pos))) (q.base d)

theorem floor : 1 ≤ Panel.fee δ h g (total b) :=
  (Nat.one_le_cast.mpr q.size).trans (q.length d)

theorem area :
    (span b:ℝ) ≤ Panel.fee δ h g (total b) ∧
    (total b:ℝ) ≤ Panel.fee δ h g (total b) ∧
    (span b:ℝ) * total b ≤ Panel.fee δ h g (total b) := by
  have v : (span b:ℝ) ≤ (h:ℝ)*h := by exact_mod_cast q.space
  have u := (mul_le_mul_of_nonneg_right v (Nat.cast_nonneg (total b))).trans (q.base d)
  exact ⟨(le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr q.size)).trans u,q.length d,u⟩

end Room

theorem paid (b : I → Box F) (H G : I → ℕ) (d : 0 < δ)
    (q : ∀ i, Room (b i) (H i) (G i)) :
    Paid F b (fun i => run (b i)) (fun i => Panel.fee δ (H i) (G i) (total (b i))) := by
  apply (pay_amend b (fun i => (q i).floor d) (fun i => (q i).area d)).seq
  exact Panel.paid_flip d (fun i => amend (b i)) H G (fun i => (q i).pos)
    (fun i => (q i).size) (fun i => (q i).enough) (fun i => (q i).tall) (fun i => (q i).flips)


end NR15.Contact
