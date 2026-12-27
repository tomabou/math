import GeneralMatching.Driver.Spec
import GeneralMatching.Walk.AncestorsCode
import GeneralMatching.Opening.Theorem

/-! 価格の調整後、内側の根を開くか未到達の対を加えて探索を続ける場合。 -/
namespace GM.Walk
open WM Search Owner Alarm Visit
noncomputable section

def expand (E : Context) (X : State) (z : ℕ) : Driver.Next :=
  .inl (commit E X (Opening.reveal (E,X,z)))

def grow (E : Context) (X : State) (i e : ℕ) : Driver.Next :=
  let f := (label E.1.1 X.1.2.2.1 i).1.getD 0
  let j := other E X i f
  .inl (commit E X (enter E.1.1 X i j e f))

namespace P
open WM.Machine WM.Machine.Code

def expand : Code ℝ (fun x : Input × ℕ => Walk.expand x.1.1 x.1.2 x.2) :=
  let r := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq Opening.P.reveal
  ((arg.fst.fst.pair (arg.fst.snd.pair r)).seq commit).inl

def grow : Code ℝ (fun x : Input × ℕ × ℕ => Walk.grow x.1.1 x.1.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst.fst.fst
  let X := arg.fst.snd
  let i := arg.snd.fst
  let q := (n.pair (X.fst.snd.snd.fst.pair i)).seq Alarm.P.label
  let f := q.fst.binary (atom .zeroI) .getD
  let j := (arg.fst.pair (i.pair f)).seq other
  let r := ((n.pair X).pair ((i.pair j).pair (arg.snd.snd.pair f))).seq enter
  ((arg.fst.fst.pair (X.pair r)).seq commit).inl

theorem expand_time (E : Context) (X : State) (z : ℕ) :
    expand.time ((E,X),z) ≤ Opening.P.reveal.time (E,X,z) +
      commit.time (E,X,Opening.reveal (E,X,z)) + 50 := by
  unfold expand; scalar_time; omega

theorem grow_time (E : Context) (X : State) (i e : ℕ) :
    let f := (label E.1.1 X.1.2.2.1 i).1.getD 0
    let j := Walk.other E X i f
    grow.time ((E,X),i,e) ≤ commit.time (E,X,Walk.enter E.1.1 X i j e f) + 5000*square E.1.1 := by
  let f := (label E.1.1 X.1.2.2.1 i).1.getD 0
  have := Alarm.P.label_time E.1.1 X.1.2.2.1 i
  have := other_time E X i f
  have := enter_time E.1.1 X i (Walk.other E X i f) e f
  have := square_le E.1.1
  unfold grow; scalar_time; unfold f at *; omega

end P

variable {E : Context} {X : State} {M : World} {G : Network} {d i j e z : ℕ}

private theorem price_positive (D : Change) (G : Network) (S : Nodes) : 1 ≤ price D G S :=
  Nat.succ_pos _

theorem expand_spec (u : Resources E G) (h : Good E G d X M)
    (o : Search.Unfold M.F M.y z) (inner : Search.Inner M.s z) :
    ∃ c, Driver.StepOk E G d X M (expand E X z) c ∧ 1 ≤ c ∧
      P.expand.time ((E,X),z) ≤ 2000000*square E.1.1*c := by
  obtain ⟨N,S,p,t⟩ := Opening.reveal_spec u h o inner
  have pos := price_positive (Opening.reveal (E,X,z)) G S
  refine ⟨_,⟨N,p.ok h u⟩,pos,?_⟩
  have := P.commit_time p u
  have := P.expand_time E X z
  have := Nat.mul_le_mul (square_pos E.1.1) pos
  simp only [Nat.mul_assoc,Nat.one_mul] at *
  omega

theorem grow_spec (u : Resources E G) (h : Good E G d X M)
    (a : Search.Arc (Search.board M.F G M.y) i e j) (l : Search.Outer M.s i)
    (r : Search.Far M.s j) :
    ∃ c, Driver.StepOk E G d X M (grow E X j e) c ∧ 1 ≤ c ∧
      P.grow.time ((E,X),j,e) ≤ 2000000*square E.1.1*c := by
  obtain ⟨f,q⟩ := far_iff.mp r
  obtain ⟨k,b,s⟩ := h.scene.legal.wait j a.right f q
  have p := h.enter a b l q s
  have t := P.grow_time E X j e
  simp only [grow,h.ready.card.color a.right,q,waitFor,Option.getD_some,h.other u b] at t ⊢
  have pos := price_positive (enter E.1.1 X j k e f) G (M.F.tips k)
  refine ⟨_,⟨_,p.ok h u⟩,pos,?_⟩
  have := P.commit_time p u
  have := Nat.mul_le_mul_left (square E.1.1) pos
  simp only [Nat.mul_assoc,Nat.mul_one] at *
  omega

end
end GM.Walk
