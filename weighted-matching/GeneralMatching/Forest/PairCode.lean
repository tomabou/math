import GeneralMatching.Forest.Pairing
import WeightedMatching.Scalar

namespace GM
open WM.Machine WM.Machine.Code
noncomputable section

theorem splitAt_length (i : ℕ) (l : Ports) :
    (splitAt i l).1.length + (splitAt i l).2.length ≤ l.length := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    change (splitStep i p (splitAt i l)).1.length + (splitStep i p (splitAt i l)).2.length ≤ _
    unfold splitStep
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem turn_length (i : ℕ) (l : Ports) : (turn i l).length ≤ l.length := by
  rw [turn,List.length_append,add_comm]
  exact splitAt_length _ _

namespace Ring.P

def splitOp : Code ℝ (fun x : (ℕ × Ports) × (Ports × Ports) × Port =>
    splitStep x.1.1 x.2.2 x.2.1) :=
  (branch (arg.snd.snd.fst.binary arg.fst.fst .eqI)
    ((atom .nil).pair (arg.snd.snd.binary arg.snd.fst.fst .cons))
    ((arg.snd.snd.binary arg.snd.fst.fst .cons).pair arg.snd.fst.snd)).castFun
      (by intro; simp [splitStep])

def split : Code ℝ (fun x : ℕ × Ports => splitAt x.1 x.2) :=
  backward arg.snd ((atom .nil).pair (.atom .nil)) splitOp

def turn : Code ℝ (fun x : ℕ × Ports => GM.turn x.1 x.2) :=
  split.seq (arg.snd.append arg.fst)

def alternate : Code ℝ GM.alternate :=
  backward arg ((atom .nil).pair (.atom .nil))
    ((arg.snd.snd.snd.binary arg.snd.fst.snd .cons).pair arg.snd.fst.fst)

def around : Code ℝ (fun x : ℕ × Ports => GM.around x.1 x.2) :=
  (turn.seq alternate).snd

theorem split_time (i : ℕ) (l : Ports) : split.time (i,l) ≤ 80*l.length+12 := by
  unfold split
  apply le_trans (backward_le _ _ _ _ 55 ?_)
  · scalar_time; omega
  · intros; rw [splitOp,time_castFun]; scalar_time; split <;> omega

theorem turn_time (i : ℕ) (l : Ports) : turn.time (i,l) ≤ 120*l.length+30 := by
  rw [turn,time_seq]
  have := split_time i l
  have := splitAt_length i l
  have h := append_le (W:=ℝ) arg.snd arg.fst (splitAt i l)
  simp only [snd,fst,arg,time_seq,time_atom,Op.steps] at h ⊢
  omega

theorem alternate_time (l : Ports) : alternate.time l ≤ 55*l.length+10 := by
  unfold alternate
  apply le_trans (backward_le _ _ _ _ 30 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

theorem around_time (i : ℕ) (l : Ports) : around.time (i,l) ≤ 175*l.length+45 := by
  have := turn_time i l
  have := turn_length i l
  have := alternate_time (GM.turn i l)
  rw [around,snd,time_seq,time_seq,time_atom]
  simp only [Op.steps]
  omega

end Ring.P
end
end GM
