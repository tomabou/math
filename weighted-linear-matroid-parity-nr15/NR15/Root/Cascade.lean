import NR15.Root.TransmitLine

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {L M D : List (Gate I F)}


theorem null_trans (a : f ⬝ᵥ y ≠ 0) (u : det f g x y = 0) (v : det f g z y = 0) :
    det f g x z = 0 := by
  apply (mul_eq_zero.mp (show (f ⬝ᵥ y) * det f g x z = 0 from ?_)).resolve_left a
  unfold det at *
  linear_combination (f ⬝ᵥ z)*u - (f ⬝ᵥ x)*v

theorem passing (L : List (Gate I F)) : Passing L := by
  induction L with
  | nil =>
    intro x y z f g u i j
    rw [miss_nil] at i j ⊢
    rcases u with u|u
    · exact null_trans u i j
    rw [exchange,neg_eq_zero] at i j ⊢
    exact null_trans u i j
  | cons v L ih => exact ih.cons v.1 v.2

def Blind (L : List (Gate I F)) (f g : I → F) (W : Set (I → F)) :=
  ∀ x ∈ W, ∀ y ∈ W, Miss L f g x y

theorem blind {W : Set (I → F)}
    (u : Seen L f y) (v : ∀ x ∈ W, Miss L f g x y) : Blind L f g W :=
  fun _ a _ b => passing L (.inl u) (v _ a) (v _ b)

theorem miss_append : Miss (L++M) f g x y ↔
    ∀ D, D.Sublist L → Miss M (visit D f g).1 (visit D f g).2 x y := by
  constructor
  · intro h D u B v
    have t := h _ (u.append v)
    rwa [probe,visit_append] at t
  intro h N u
  obtain ⟨D,B,rfl,t,v⟩ := List.sublist_append_iff.mp u
  rw [probe,visit_append]
  exact h _ t _ v

theorem Blind.tail {W : Set (I → F)}
    (a : Blind [] f g W) (b : ∀ u ∈ M, u.1 ∈ W) : Blind M f g W := by
  induction M generalizing f g with
  | nil => exact a
  | cons u M ih =>
    have w := b u List.mem_cons_self
    have m : ∀ z ∈ M, z.1 ∈ W := fun z t => b _ (List.mem_cons_of_mem _ t)
    intro x s y t
    apply miss_cons.mpr
    refine ⟨ih a m _ s _ t,ih ?_ m _ s _ t⟩
    intro p i q j
    rw [miss_nil,det,eval,eval,miss_nil.mp (a _ w _ i),miss_nil.mp (a _ w _ j),
      mul_zero,zero_mul,sub_zero]

theorem Blind.extend {W : Set (I → F)}
    (a : Blind L f g W) (b : ∀ u ∈ M, u.1 ∈ W) : Blind (L++M) f g W := by
  intro x s y t
  rw [miss_append]
  intro D m
  have l : Blind [] (visit D f g).1 (visit D f g).2 W :=
    fun _ i _ j => miss_nil.mpr (a _ i _ j D m)
  exact l.tail b _ s _ t

def slice (Q : Finset I) (c : I → F) := {x | On Q x ∧ c ⬝ᵥ x = 0}
theorem Blind.weaken {V W : Set (I → F)} (a : Blind L f g W) (b : V ⊆ W) :
    Blind L f g V := fun _ s _ t => a _ (b s) _ (b t)

end NR15.Root.Flag
