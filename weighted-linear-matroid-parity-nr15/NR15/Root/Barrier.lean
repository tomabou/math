import NR15.Root.LastFlag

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


def Saturated (K : Matrix I I F) (h : I → I) (f : I → F) :=
  ∀ g, (∀ S, Path.Choice h id S → S.Nonempty → ¬ Hit K S f g) →
    ∃ t : F, g = t • f

def OpenAt (L : List (Gate I F)) (f : I → F) (W : Set (I → F)) :=
  ∃ x ∈ W, Seen L f x

structure Barrier (K : Matrix I I F) (h : I → I) (S : Finset I) (W : Set (I → F)) : Prop where
  axis : ∀ x ∈ W, On S x
  limited : ∃ g, On S g ∧ g ≠ 0 ∧ ∀ x ∈ W, g ⬝ᵥ x = 0
  meets : ∀ Q, Path.Choice h id Q → (Q ∩ S).Nonempty →
    ∃ x ∈ W, Rad K (Q ∩ S) x ∧ x ≠ 0

theorem zero_disjoint (a : On S x) (b : On T y) (d : Disjoint S T) :
    x ⬝ᵥ y = 0 := by
  apply sum_eq_zero
  intro i _
  by_cases n : i ∈ S
  · rw [b _ (fun s => disjoint_left.mp d n s),mul_zero]
  rw [a _ n,zero_mul]

variable {W : Set (I → F)}

theorem remote (st : DNS.Spine.Stars K h) (a : Barrier K h S W) (b : Saturated K h f)
    (m : S ≠ univ) (n : ∀ x ∈ W, f ⬝ᵥ x = 0)
    (u : ∀ x ∈ W, ∀ i ∉ S, K i ⬝ᵥ x = 0) : False := by
  obtain ⟨c,w,g,t⟩ := a.limited
  have z (Q) (q : Path.Choice h id Q) (h : (Q ∩ S).Nonempty) :
      ∃ x ∈ W, Rad K Q x ∧ f ⬝ᵥ x = 0 ∧ x ≠ 0 := by
    obtain ⟨x,e,p,d⟩ := a.meets _ q h
    refine ⟨x,e,⟨p.1.mono inter_subset_left,?_⟩,n _ e,d⟩
    intro i v
    by_cases s : i ∈ S
    · exact p.2 _ (mem_inter.mpr ⟨v,s⟩)
    exact u _ e i s
  obtain ⟨s,v⟩ := b c (by
    intro Q r e k
    rcases (Q ∩ S).eq_empty_or_nonempty with d|p
    · obtain ⟨x,y,l,i⟩ := flat_choice st r e f
      exact i (k _ y l (zero_disjoint w y.1 (disjoint_iff_inter_eq_empty.mpr d).symm))
    obtain ⟨x,p,q,y,j⟩ := z _ r p
    exact j (k _ q y (t _ p)))
  have l : On S f := by
    intro i p
    have e := w _ p
    rw [v,Pi.smul_apply,smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (fun b => g (by rw [v,b,zero_smul]))
  obtain ⟨i,d⟩ := not_forall.mp (mt eq_univ_of_forall m)
  obtain ⟨r,p⟩ := b (axis F i) (by
    intro Q q e k
    rcases (Q ∩ S).eq_empty_or_nonempty with m|u
    · obtain ⟨x,y,l₁,j⟩ := flat_choice st q e (axis F i)
      exact j (k _ y (zero_disjoint l y.1 (disjoint_iff_inter_eq_empty.mpr m).symm) l₁)
    obtain ⟨x,p,q,y,j⟩ := z _ q u
    exact j (k _ q y (by rw [axis_dot]; exact a.axis _ p _ d)))
  have c := congrFun p i
  simp [axis,l _ d] at c

end NR15.Root.Flag
