import GeneralMatching.Walk.Commit

/-! 列挙、価格の更新、辺列の取得、予約の再計算の合成費用。 -/
namespace GM.Walk.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit
noncomputable section

abbrev Transition := Context × State × Change
abbrev Invoice := Transition × Reals × List ℕ

def fromState : Code ℝ (fun x : Context × State => Walk.fromState x.1 x.2) :=
  let b := arg.snd.fst.snd
  (arg.fst.fst.fst.pair arg.snd.fst.fst).pair
    (b.fst.fst.pair (b.snd.fst.pair arg.snd.snd.fst.fst))

def path : Code ℝ (fun x : Context × Change => Walk.path x.1 x.2) :=
  (arg.fst.fst.pair arg.snd.snd.snd).seq Visit.P.leaves

def use : Code ℝ (fun x : Context × Site × Reals => Walk.use x.1 x.2.1 x.2.2) :=
  let b := arg.snd.fst
  (arg.fst.fst.fst.pair arg.fst.snd.fst).pair
    (b.fst.pair (b.snd.fst.pair arg.snd.snd))

def pay : Code ℝ (fun x : Invoice => Walk.pay x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let z := arg.fst.snd.fst
  let d := arg.fst.snd.snd
  let a := arg.snd.fst
  let env := (arg.fst.fst.pair (d.fst.fst.pair a)).seq use
  let p := d.fst.snd.fst.pair z.snd.fst.snd.snd
  let t := (env.pair (p.pair (d.snd.fst.pair arg.snd.snd))).seq Alarm.P.refill
  (z.fst.fst.pair d.fst.fst).pair ((a.pair t).pair d.fst.snd.snd)

def install : Code ℝ (fun x : Transition × List ℕ =>
    Walk.install x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let env := (arg.fst.fst.pair arg.fst.snd.fst).seq fromState
  let l := (arg.fst.fst.fst.fst.pair (arg.fst.fst.snd.snd.pair arg.snd)).seq Visit.P.gather
  (arg.fst.pair (((env.pair arg.snd).seq Visit.P.expose).pair l)).seq pay

def commit : Code ℝ (fun x : Transition => Walk.commit x.1 x.2.1 x.2.2) :=
  (arg.pair ((arg.fst.pair arg.snd.snd).seq path)).seq install

theorem fromState_time (E : Context) (X : State) : fromState.time (E,X) ≤ 80 := by
  unfold fromState; scalar_time; omega

theorem use_time (E : Context) (B : Site) (a : Reals) : use.time (E,B,a) ≤ 70 := by
  unfold use; scalar_time; omega

theorem pay_time (E : Context) (X : State) (D : Change) (a : Reals) (l : List ℕ) :
    pay.time ((E,X,D),a,l) ≤ 4850*square E.1.1*(D.2.1.length+l.length)+400 := by
  have := use_time E D.1.1 a
  have ht := Alarm.P.refill_time (Walk.use E D.1.1 a) (D.1.2.1,X.2.1.2.2) D.2.1 l
  rw [show (Walk.use E D.1.1 a).1.1 = E.1.1 by rfl] at ht
  unfold pay; scalar_time; omega

theorem install_time (E : Context) (X : State) (D : Change) (l : List ℕ) :
    install.time ((E,X,D),l) ≤
      5000*square E.1.1*(D.2.1.length+l.length+(gather E.1.1 E.2.2 l).length) + 620 := by
  have := fromState_time E X
  have ht := Visit.P.expose_time (Walk.fromState E X) l
  rw [show (Walk.fromState E X).1.1 = E.1.1 by rfl] at ht
  have := Visit.P.gather_time E.1.1 E.2.2 l
  have := pay_time E X D (expose (Walk.fromState E X) l) (gather E.1.1 E.2.2 l)
  have := Nat.mul_le_mul_right l.length (square_le E.1.1)
  have := Nat.mul_le_mul_right (gather E.1.1 E.2.2 l).length (square_pos E.1.1)
  unfold install; scalar_time
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at *
  omega

theorem commit_time {E : Context} {X : State} {D : Change} {M N : World}
    {G : Network} {d : ℕ} {S : Nodes} (p : Shifted E G d X M D N S) (u : Resources E G) :
    commit.time (E,X,D) ≤ 6500*square E.1.1*price D G S := by
  obtain ⟨cat,ht⟩ := p.view.ok u.size
  change Visit.P.leaves.time (E.1,D.2.2) ≤ _ at ht
  change Catalog S id (Walk.path E D) at cat
  have t := install_time E X D (Walk.path E D)
  rw [cat.length,u.neighbours.gather_len cat (p.result.scene.leaves ▸ p.transfer.sub)] at t
  have := Nat.mul_le_mul_right S.card (square_le E.1.1)
  have := square_le E.1.1
  unfold commit path price; scalar_time
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.mul_one,Nat.one_mul] at *
  omega

end
end GM.Walk.P

