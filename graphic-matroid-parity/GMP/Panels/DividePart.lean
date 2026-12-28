import GMP.Panels.DividePair

namespace GMP.Panels.Subdivision

open Finset Sum Matrix Equiv UMP.Augment

variable {X I C : Type} [DecidableEq X] [DecidableEq I] [Fintype X] [Fintype I]
  {A : Matrix X X Bit} {m : X → X} {b : X → Prop} {s : Finset I} {σ : Perm I}

open UMP.Shell.Chain

variable {R : Type} [DecidableEq R] [Fintype R] {M : Matrix (V I R) (V I R) Bit}
  {U : Finset (V I R)}

def narrow (S : Finset I) (W : Finset R) : V ↥S ↥W → V I R :=
  Sum.map Subtype.val (Sum.map Subtype.val Subtype.val)

structure Minor (M : Matrix (V I R) (V I R) Bit) (S : Finset I) (W : Finset R) : Prop where
  two : W.card = 2
  regular : (M.submatrix (narrow S W) (narrow S W)).det ≠ 0

namespace Section

variable (P : Section M mate U)
include P

omit [Fintype R] in
theorem input {i : I} : i ∈ steps U ↔ inr (inl i) ∈ U :=
  ⟨fun e => P.closed (inl i) (step_iff.mp e),fun e => step_iff.mpr (P.closed (inr (inl i)) e)⟩

theorem inside (i : V ↥(steps U) ↥(roots U)) :
    narrow (steps U) (roots U) i ∈ U := by
  rcases i with i|(i|r)
  · exact step_iff.mp i.property
  · exact P.input.mp i.property
  exact root_iff.mp r.property

def lift (P : Section M mate U) (i : V ↥(steps U) ↥(roots U)) : ↥U :=
  ⟨_,P.inside i⟩

theorem all : Function.Bijective P.lift := by
  constructor
  · have inj : Function.Injective (narrow (steps U) (roots U)) :=
      Sum.map_injective.mpr ⟨Subtype.val_injective,
        Sum.map_injective.mpr ⟨Subtype.val_injective,Subtype.val_injective⟩⟩
    exact fun _ _ e => inj (congrArg Subtype.val e)
  rintro ⟨i|(i|r),e⟩
  · exact ⟨inl ⟨_,step_iff.mpr e⟩,rfl⟩
  · exact ⟨inr (inl ⟨_,P.input.mpr e⟩),rfl⟩
  exact ⟨inr (inr ⟨_,root_iff.mpr e⟩),rfl⟩

theorem minor : Minor M (steps U) (roots U) := by
  refine ⟨(fixed U).symm.trans P.two,?_⟩
  have eq := det_submatrix_equiv_self (Equiv.ofBijective P.lift P.all)
    (M.submatrix (Subtype.val : ↥U → V I R) Subtype.val)
  exact eq.trans_ne P.regular

end Section

theorem bound {b' : V I R → Prop} [DecidablePred b'] (H : Divisible M mate b') (F : Finset C)
    (occurs : Finset I → C → Prop)
    (blocked : ∀ S W, Minor M S W → ∃ c ∈ F, occurs S c)
    (common : ∀ S W T Z, Minor M S W → Minor M T Z → ∀ c ∈ F,
      occurs S c → occurs T c → ¬Disjoint S T) :
    Fintype.card R ≤ 2*F.card := by
  rw [← fixed_univ (I := I)]
  apply count H F (fun U => occurs (steps U))
  · exact fun _ e => blocked _ _ e.minor
  intro U V u v c mem m n sep
  apply common _ _ _ _ u.minor v.minor _ mem m n
  exact Finset.disjoint_left.mpr fun i a d => Finset.disjoint_left.mp sep (step_iff.mp a) (step_iff.mp d)

end GMP.Panels.Subdivision

