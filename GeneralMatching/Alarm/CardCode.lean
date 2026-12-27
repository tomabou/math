import GeneralMatching.Alarm.Keep

/-! 節点情報の取得と時刻に応じた算術。 -/
namespace GM.Alarm.P
open WM WM.Machine WM.Machine.Code Search Owner GM.Priority
noncomputable section

def read : Code ℝ (fun x : ℕ × Cards × ℕ => Alarm.read x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary ((atom .none).pair ((atom .zero).pair (atom .zero))) .getD
def label : Code ℝ (fun x : ℕ × Cards × ℕ => Alarm.label x.1 x.2.1 x.2.2) :=
  read.fst.binary ((atom .none).pair (atom .none)) .getD

def negative : Code ℝ (fun x : ℝ => -x) :=
  ((atom .zero).binary arg .minus).castFun (fun _ => zero_sub _)

def speed : Code ℝ (fun x : ℝ × Option Search.Label => Alarm.speed x.1 x.2) :=
  caseOpt arg.snd (atom .zero) (branch (arg.snd.fst.unary .present)
    (branch (arg.snd.snd.unary .present) (arg.fst.fst.seq negative) (atom .zero)) arg.fst.fst)
def value : Code ℝ (fun x : ℝ × Card => Alarm.value x.1 x.2) :=
  arg.snd.snd.fst.binary ((arg.fst.pair arg.snd.fst).seq speed) .plus
def offset : Code ℝ (fun x : ℝ × Card => Alarm.offset x.1 x.2) :=
  arg.snd.snd.snd.binary ((arg.fst.pair arg.snd.fst).seq speed) .plus

theorem read_time (n : ℕ) (h : Cards) (i : ℕ) : read.time (n,h,i) ≤ 151*n+55 := by
  have := Trie.P.get_time (W:=ℝ) n i h
  unfold read; scalar_time; omega

theorem label_time (n : ℕ) (h : Cards) (i : ℕ) : label.time (n,h,i) ≤ 151*n+66 := by
  have := read_time n h i
  unfold label; scalar_time; omega

theorem negative_time (τ : ℝ) : negative.time τ ≤ 6 := by
  unfold negative; rw [time_castFun]; scalar_time; omega

theorem speed_time (τ : ℝ) (p : Option Search.Label) : speed.time (τ,p) ≤ 50 := by
  have := negative_time τ
  unfold speed; scalar_time
  cases p with
  | none => simp only [Option.elim]; omega
  | some c =>
    simp only [Option.elim]
    split
    · split <;> omega
    omega

theorem value_time (τ : ℝ) (c : Card) : value.time (τ,c) ≤ 75 := by
  have := speed_time τ c.1
  unfold value; scalar_time; omega

theorem offset_time (τ : ℝ) (c : Card) : offset.time (τ,c) ≤ 75 := by
  have := speed_time τ c.1
  unfold offset; scalar_time; omega

end
end GM.Alarm.P

