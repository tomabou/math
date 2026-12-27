import GeneralMatching.Walk.Decision
import GeneralMatching.Walk.Resume
import GeneralMatching.Walk.Meet

/-! 時計を進めた後の、現在の外部辺一つに対する処理。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section
variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l : List ℕ}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}


def act (E : Context) (X : State) (e i j : ℕ) :=
  if (label E.1.1 X.1.2.2.1 i).1.isSome then grow E X i e
  else if (label E.1.1 X.1.2.2.1 j).1.isSome then grow E X j e
  else meet E X i j e

namespace P
open WM.Machine WM.Machine.Code

abbrev EdgeIn := Input × ℕ × ℕ × ℕ

def act : Code ℝ (fun x : EdgeIn => Walk.act x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let n := arg.fst.fst.fst.fst
  let h := arg.fst.snd.fst.snd.snd.fst
  let e := arg.snd.fst
  let i := arg.snd.snd.fst
  let j := arg.snd.snd.snd
  let a := ((n.pair (h.pair i)).seq Alarm.P.label).fst.unary .present
  let b := ((n.pair (h.pair j)).seq Alarm.P.label).fst.unary .present
  branch a ((arg.fst.pair (i.pair e)).seq grow)
    (branch b ((arg.fst.pair (j.pair e)).seq grow)
      (((arg.fst.pair arg.snd.snd).pair e).seq meet))

theorem act_time (E : Context) (X : State) (e i j : ℕ) :
    act.time ((E,X),e,i,j) ≤
      (if (label E.1.1 X.1.2.2.1 i).1.isSome then grow.time ((E,X),i,e)
       else if (label E.1.1 X.1.2.2.1 j).1.isSome then grow.time ((E,X),j,e)
       else meet.time (((E,X),i,j),e)) + 302*E.1.1+350 := by
  have := Alarm.P.label_time E.1.1 X.1.2.2.1 i
  have := Alarm.P.label_time E.1.1 X.1.2.2.1 j
  unfold act; scalar_time
  split
  · omega
  split <;> omega

end P

theorem act_spec (u : Resources E G) (h : Good E G d X M) (a : ReadyEdge M G e i j) :
    ∃ c, Driver.StepOk E G d X M (act E X e i j) c ∧ 1 ≤ c ∧
      P.act.time ((E,X),e,i,j) ≤ 13000000*square E.1.1*c := by
  have run := P.act_time E X e i j
  obtain ⟨edge,w⟩ := a
  simp only [act,h.ready.card.color edge.left,h.ready.card.color edge.right] at run ⊢
  rcases w with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · obtain ⟨c,q,pos,t⟩ := grow_spec u h edge l r
    simp only [show (M.s i).1 = none from l,Option.isSome_none,Bool.false_eq_true,
      if_false,r.1,if_true] at run ⊢
    refine ⟨c,q,pos,?_⟩
    have := Nat.mul_le_mul (square_le E.1.1) pos
    rw [Nat.mul_one] at this
    simp only [Nat.mul_assoc] at t ⊢
    omega
  · obtain ⟨c,q,pos,t⟩ := grow_spec u h edge.symm r l
    rw [if_pos l.1] at run ⊢
    refine ⟨c,q,pos,?_⟩
    have := Nat.mul_le_mul (square_le E.1.1) pos
    rw [Nat.mul_one] at this
    simp only [Nat.mul_assoc] at t ⊢
    omega
  · obtain ⟨c,q,pos,t⟩ := meet_spec u h edge l r
    simp only [show (M.s i).1 = none from l,show (M.s j).1 = none from r,
      Option.isSome_none,Bool.false_eq_true,if_false] at run ⊢
    refine ⟨c,q,pos,?_⟩
    have := Nat.mul_le_mul (square_le E.1.1) pos
    rw [Nat.mul_one] at this
    simp only [Nat.mul_assoc] at t ⊢
    omega

end
end GM.Walk
