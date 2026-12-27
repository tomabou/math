import GeneralMatching.Walk.Close

/-! 根の選別と、閉路上の子の双対変数を固定するプログラム。 -/
namespace GM.Walk.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit
noncomputable section


def chosen : Code ℝ (fun x : (Bool × ℕ × Cards × List ℕ) × ℕ =>
    decide ((!(Alarm.label x.1.2.1 x.1.2.2.1 x.2).1.isSome) = x.1.1)) :=
  let u := ((arg.fst.snd.fst.pair (arg.fst.snd.snd.fst.pair arg.snd)).seq Alarm.P.label).fst.unary .present
  (branch arg.fst.fst (u.unary .negB) u).castFun (by
    rintro ⟨⟨b,n,h,l⟩,i⟩
    cases b <;> cases (Alarm.label n h i).1.isSome <;> rfl)

def chooseRoots : Code ℝ (fun x : Bool × ℕ × Cards × List ℕ =>
    Walk.chooseRoots x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  arg.snd.snd.snd.filter chosen

theorem chosen_time (b : Bool) (n : ℕ) (h : Cards) (l : List ℕ) (i : ℕ) :
    chosen.time ((b,n,h,l),i) ≤ 151*n+130 := by
  have := Alarm.P.label_time n h i
  unfold chosen; rw [time_castFun]; scalar_time
  split <;> omega

theorem chooseRoots_time (b : Bool) (n : ℕ) (h : Cards) (l : List ℕ) :
    chooseRoots.time (b,n,h,l) ≤ (170*n+220)*l.length+20 := by
  unfold chooseRoots
  apply le_trans (filter_le _ _ _ (170*n+130) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i _; have := chosen_time b n h l i; omega

end
end GM.Walk.P

