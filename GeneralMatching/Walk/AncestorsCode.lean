import GeneralMatching.Walk.Ancestors

/-! 端点、連続する二辺、共通祖先の取得費用。 -/
namespace GM.Walk.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit
noncomputable section


abbrev Request := Input × ℕ × ℕ

def tips : Code ℝ (fun x : Input × ℕ => Walk.tips x.1.1 x.1.2 x.2) :=
  let q := arg.fst.fst.fst.fst
  let b := arg.fst.snd.fst.snd.fst.fst
  let w := (q.pair (arg.fst.fst.snd.fst.pair arg.snd)).seq Search.P.load
  ((q.pair (b.pair w.fst)).seq Owner.P.owner).pair
    ((q.pair (b.pair w.snd.fst)).seq Owner.P.owner)

def other : Code ℝ (fun x : Request => Walk.other x.1.1 x.1.2 x.2.1 x.2.2) :=
  ((arg.fst.pair arg.snd.snd).seq tips).extend
    ((arg.snd.fst.binary arg.snd.snd .plusI).binary arg.fst.snd.fst .minusI)

def backStep : Code ℝ (fun x : Request => Walk.backStep x.1.1 x.1.2 x.2.1 x.2.2) :=
  let n := arg.fst.fst.fst.fst
  let h := arg.fst.snd.fst.snd.snd.fst
  let j := arg.snd.snd
  let a := (n.pair (h.pair j)).seq Alarm.P.label
  let e := a.fst.binary (atom .zeroI) .getD
  let f := a.snd.binary (atom .zeroI) .getD
  let k := (arg.fst.pair (j.pair e)).seq other
  arg.snd.fst.pair (j.pair (f.pair (e.pair k)))

def readStep : Code ℝ Walk.readStep :=
  let n := arg.fst.fst.fst.fst
  let h := arg.fst.snd.fst.snd.snd.fst
  let a := (n.pair (h.pair arg.snd)).seq Alarm.P.label
  caseOpt a.snd (atom .none)
    (((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq backStep).unary .some)

def ancestors : Code ℝ (fun x : Request => Walk.ancestors x.1.1 x.1.2 x.2.1 x.2.2) :=
  let d := arg.fst.fst.fst
  ((d.fst.pair ((nat 4).binary d.snd .mulI)).pair arg).seq (Search.P.find readStep)

theorem tips_time (E : Context) (X : State) (e : ℕ) :
    tips.time ((E,X),e) ≤ 900*square E.1.1 := by
  have := Search.P.load_time E.1.1 E.2.1 e
  have := Owner.P.owner_time E.1.1 X.1.2.1.1 (Search.load E.1.1 E.2.1 e).1
  have := Owner.P.owner_time E.1.1 X.1.2.1.1 (Search.load E.1.1 E.2.1 e).2.1
  have := square_le E.1.1
  unfold tips; scalar_time; unfold square at *; omega

theorem other_time (E : Context) (X : State) (i e : ℕ) :
    other.time ((E,X),i,e) ≤ 950*square E.1.1 := by
  have := tips_time E X e
  have := square_pos E.1.1
  unfold other; scalar_time; omega

theorem backStep_time (E : Context) (X : State) (i j : ℕ) :
    backStep.time ((E,X),i,j) ≤ 1600*square E.1.1 := by
  have := Alarm.P.label_time E.1.1 X.1.2.2.1 j
  have := other_time E X j ((Alarm.label E.1.1 X.1.2.2.1 j).1.getD 0)
  have := square_le E.1.1
  unfold backStep; scalar_time; omega

theorem readStep_time (E : Context) (X : State) (i : ℕ) :
    readStep.time ((E,X),i) ≤ 2000*square E.1.1 := by
  have := Alarm.P.label_time E.1.1 X.1.2.2.1 i
  have := square_le E.1.1
  unfold readStep; scalar_time
  cases (Alarm.label E.1.1 X.1.2.2.1 i).2 with
  | none => simp only [Option.elim]; omega
  | some j => have := backStep_time E X i j; simp only [Option.elim]; omega


theorem ancestors_spec {E : Context} {X : State} {G : Network} {d i j : ℕ} {M : World}
    (u : Resources E G) (h : Good E G d X M)
    (hi : i ∈ light (board M.F G M.y) M.s) (hj : j ∈ light (board M.F G M.y) M.s) :
    let a := Walk.ancestors E X i j
    Hit (board M.F G M.y) M.s i j a ∧
      ancestors.time ((E,X),i,j) ≤ 13000*square E.1.1*(Search.len a+1) := by
  obtain ⟨hit,t⟩ := Search.find_spec readStep h.scene.legal.toForest
    (h.ready.sm.sub M.F.roots) h.toFoundation.bound hi hj (h.steers u)
    (fun v _ => readStep_time E X v)
  refine ⟨hit,?_⟩
  let a := Walk.ancestors E X i j
  apply le_trans _ (show (12000*square E.1.1+1000)* (Search.len a+1) ≤
      13000*square E.1.1*(Search.len a+1) from
    Nat.mul_le_mul_right _ (by have := square_pos E.1.1; omega))
  have p := Nat.mul_le_mul_right (Search.len a+1) (square_le E.1.1)
  unfold ancestors; scalar_time; rw [nat_time]
  simp only [a,Walk.ancestors,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
    Nat.mul_assoc] at *
  omega

end
end GM.Walk.P
