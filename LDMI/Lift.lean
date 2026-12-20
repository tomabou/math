import LDMI.Reduction

open Finset Sum
open scoped symmDiff
namespace LDMI
namespace Reduction

variable {E X Y B K W : Type*} [DecidableEq E] [LinearOrder X] [LinearOrder Y] [DecidableEq B]
  [Fintype E] [Fintype X] [Fintype Y] [Fintype B]
  [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1000

variable (B) (I : Input E X Y K W)

def total (u : Triple E X Y) : Finset (Vertex E X Y B) :=
  (((Side.pick u.1 u.2.1 I.ul).disjSum (Side.pick u.1 u.2.2 I.ur)).disjSum
    ((u.2.1.disjSum u.2.2).disjSum (extras I))).disjSum ∅

theorem union (u : Triple E X Y) : (reduce B I).f.req ∪ selected B u = total B I u := by
  ext i
  rcases i with (((((_|_)|_)|((_|_)|_))|((_|_)|_))|_) <;>
    simp only [reduce,frame,required,Side.pick,total,selected,mem_union,
      inl_mem_disjSum,inr_mem_disjSum,notMem_empty] <;> simp

theorem extra_card : (extras I).card = (I.ul.card + I.ur.card) % 2 := by
  unfold extras; split
  · simp [*]
  · simp only [card_empty]; omega

theorem dummy_even (h : I.Good) {u : Triple E X Y} (t : I.Tests u) :
    ((u.2.1.disjSum u.2.2).disjSum (extras I)).card % 2 = 0 := by
  have hl := t.1.even h.1
  have hr := t.2.even h.2
  rw [card_disjSum] at hl hr
  rw [card_disjSum,card_disjSum,extra_card]
  have := card_xor u.1 I.ul
  have := card_xor u.1 I.ur
  omega

theorem feasible (h : I.Good) (u : Triple E X Y) :
    (reduce B I).Feasible (selected B u) ↔ I.Feasible (I.toggle u) := by
  rw [← I.test_iff, Problem.Feasible,and_iff_right (choice B I u),union]
  let L := Side.mat I.left I.ul
  let R := Side.mat I.right I.ur
  let D := dummy K X Y
  have l : Alt L := Side.alt h.1 _
  have r : Alt R := Side.alt h.2 _
  have a : Alt D := alt_stair key
  change Reg (blocks (blocks (blocks L R) D) (zeroBlock B K)) _ ↔ _
  unfold total
  rw [reg_sum ((l.blocks r).blocks a) (zero_alt B),and_iff_left (reg_empty _),
    reg_sum (l.blocks r) a,reg_sum l r]
  unfold L R D dummy
  rw [Side.reg h.1,Side.reg h.2,reg_stair key_inj]
  exact and_iff_left_of_imp (dummy_even I h)

def answer (g : Option (Finset (Vertex E X Y B))) := g.map fun G => I.toggle (recover G)

theorem answer_spec (h : I.Good) {g : Option (Finset (Vertex E X Y B))}
    (p : (reduce B I).Spec g) : I.Spec (answer B I g) := by
  cases g with
  | none =>
    rintro ⟨u,hu⟩
    apply p
    exact ⟨selected B (I.toggle u),(feasible B I h _).mpr (by simpa using hu)⟩
  | some G =>
    obtain ⟨hg,opt⟩ := p
    have e := cover B I hg.1
    refine ⟨(feasible B I h _).mp (by rwa [e]), ?_⟩
    intro v hv
    have h' := (feasible B I h (I.toggle v)).mpr (by simpa using hv)
    have c := opt _ h'
    rw [← e,amount,amount,I.loss,I.loss,Input.toggle_toggle] at c
    linarith only [c]

theorem sizes :
    Fintype.card (Vertex E X Y B) =
      4 * Fintype.card E + 2 * (Fintype.card X + Fintype.card Y) + 1 + 2 * Fintype.card B ∧
    (reduce B I).f.real.card = 2 * (Fintype.card E + Fintype.card X + Fintype.card Y) ∧
    (reduce B I).f.req.card ≤ 2 * Fintype.card E + 1 ∧
    (reduce B I).f.bank.card = Fintype.card B := by
  have hl : I.ul.card ≤ Fintype.card E := card_le_univ _
  have hr : I.ur.card ≤ Fintype.card E := card_le_univ _
  simp only [Vertex,Main,Side,Dummies,Fintype.card_sum,Fintype.card_fin,reduce,frame,
    selected,required,Side.pick,card_disjSum,card_empty,card_univ,extra_card]
  omega

end Reduction
end LDMI
