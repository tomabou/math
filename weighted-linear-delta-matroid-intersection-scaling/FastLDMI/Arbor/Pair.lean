import FastLDMI.Arbor.Law
import FastLDMI.Arbor.Trim

/-! # Exposed child laws at the two kinds of leaves -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle
noncomputable section
variable {V K U : Type} [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V}
  {L R J : Matrix V V K} {q : V → ℤ} {e : U → V} {k a : U}

namespace Pair
variable (y : Pair P C h q L R J) (s : Span C e) (x : e k = h) (b : e a = P.mate h)
include y

theorem hub : C h := (y.two _).mpr (Or.inl rfl)

theorem partner : C (P.mate h) := (y.two _).mpr (Or.inr rfl)

theorem mate (u : C i) : C (P.mate i) := by
  rcases (y.two _).mp u with rfl|rfl
  · exact y.partner
  rw [y.returnTo]; exact y.hub

theorem no_fixed (u : C i) : P.mate i ≠ i := by
  rcases (y.two _).mp u with rfl|rfl
  · exact Ne.symm y.ne
  rw [y.returnTo]; exact y.ne

include x b

theorem separate : k ≠ a := fun z => y.ne (x.symm.trans ((congrArg e z).trans b))

include s

theorem cases (i : U) : i = k ∨ i = a := by
  rcases (y.two _).mp (s.mem i) with t|t
  · exact Or.inl (s.inj (t.trans x.symm))
  exact Or.inr (s.inj (t.trans b.symm))

theorem all : ({k,a} : Finset U) = univ := by
  ext i; simp only [mem_insert,mem_singleton,mem_univ,iff_true]; exact y.cases s x b i

theorem size : Fintype.card U = 2 := by
  rw [← card_univ,← y.all s x b]; simp [y.separate x b]

theorem legal (S : Finset U) : P.paired e S ↔ S = ∅ ∨ S = univ := by
  have l := y.separate x b
  have w : e a = P.mate (e k) := by rw [x,b]
  have t : e k = P.mate (e a) := by rw [x,b,y.returnTo]
  constructor
  · intro p
    by_cases g : S = ∅
    · exact Or.inl g
    right
    obtain ⟨i,u⟩ := nonempty_iff_ne_empty.mpr g
    obtain ⟨j,v,_,z⟩ := p _ u
    apply eq_univ_of_forall
    intro r
    have f := y.cases s x b r
    have m := y.cases s x b i
    have n := y.cases s x b j
    grind
  rintro (rfl|rfl) i u
  · simp at u
  rcases y.cases s x b i with rfl|rfl
  · exact ⟨_,mem_univ _,w,l⟩
  exact ⟨_,mem_univ _,t,Ne.symm l⟩

theorem law :
    (P.tile e q L).SameLaw (Table.pair (q ∘ e) (L.submatrix e e) (J.submatrix e e)) := by
  refine ⟨y.legal s x b,fun S u => ?_,rfl,?_⟩
  · change cost _ _ = cost _ _
    rcases (y.legal s x b S).mp u with rfl|rfl
    · simp [cost]
    rw [← y.all s x b,cost,cost,sum_pair (y.separate x b),sum_pair (y.separate x b)]
    simp only [Function.comp_apply,x,b,y.amount]
  rw [y.contact s]; exact (Table.pair_map (y.unit s) _ _).symm

omit x s b in
theorem face (p : Alt P.mat) : Face P C h q L := by
  refine ⟨y.hub,fun _ => y.mate,fun i d z => (y.no_fixed d z).elim,?_,
    fun v => (y.ne v.symm).elim,y.unit,?_⟩
  · intro i u
    rcases (y.two _).mp u with rfl|rfl
    · rfl
    exact y.parity
  intro U _ _ e s k x
  obtain ⟨a,b⟩ := s.fill _ y.partner
  apply (y.law s x b).good
  apply Table.pair_good (y.unit s) _ _ (y.size s x b)
  · rw [y.contact s]
    exact Table.inBasis_alt (alt_neg (show Alt (P.mat.submatrix e e) from ⟨fun _ => p.diag _,fun _ _ => p.skew _ _⟩)) _
  exact fun {i j} n => y.price _ _ (s.mem i) (s.mem j) n

end Pair
end
end FastLDMI.Arbor
