import FastLDMI.Arbor.Law

/-! # Singleton axes remain isolated -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor.OrdinaryPoint
open Polar Bundle
variable {V K U : Type} [Field K] [Fintype U] [DecidableEq U]
  {P : Input V K} {C : V → Prop} {h i j : V}
  {L : Matrix V V K} {e : U → V} {k a : U}

variable (y : OrdinaryPoint P C h L) (s : Span C e)
include y

theorem member : C h := (y.singleton h).mpr rfl

include s

theorem val (i : U) : e i = h := (y.singleton _).mp (s.mem i)
theorem eq (i j : U) : i = j := s.inj ((y.val s i).trans (y.val s j).symm)

theorem linear : L.submatrix e e = 1 := by
  ext i j; rw [y.eq s i j]; simp [y.val s,y.read]

theorem law (p : Alt P.mat) (q : V → ℤ) :
    (P.tile e q L).SameLaw (Table.terminal K (q ∘ e)) := by
  have t (S : Finset U) : P.paired e S ↔ S = ∅ := by
    constructor
    · intro v
      apply eq_empty_iff_forall_notMem.mpr
      intro i n
      obtain ⟨j,_,_,d⟩ := v i n
      exact d (y.eq s i j)
    rintro rfl i a; simp at a
  refine ⟨t,fun J v => ?_,rfl,?_⟩
  · rw [(t _).mp v]; simp [Input.tile,Table.terminal,cost]
  have b : P.mat.submatrix e e = 0 := by ext; simp [y.val s,p.diag]
  simp [Input.tile,Table.terminal,screen,b,y.linear s]

omit s in
theorem face (p : Alt P.mat) (q : V → ℤ) : Face P C h q L := by
  refine ⟨y.member,fun i a => ?_,fun i a _ j b => ?_,fun i a => ?_,
    fun _ => y.read,?_,?_⟩
  · rw [(y.singleton _).mp a,y.fixed]; exact y.member
  · exact ((y.singleton _).mp a).trans ((y.singleton _).mp b).symm
  · rw [(y.singleton _).mp a]
  · intro U _ _ e s; rw [y.linear s,det_one]; exact isUnit_one
  intro U _ _ e s k _
  exact (y.law s p q).good (Table.terminal_good K _ _ (fun j => y.eq s j k))

end FastLDMI.Arbor.OrdinaryPoint
