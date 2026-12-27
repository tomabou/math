import GeneralMatching.Preprocess

/-!
# 一般入力から完全解が存在する正規化入力への費用込みの帰着

二回の最適化は別々の作業配列を使う。各入力で必要な行数の
独立な乱数表を使い、二つの実行の操作数を合計する。
-/
namespace GM.Reduction
open WM.Machine WM.Machine.Code
open WM.Machine.Cmd (onInput)
open Double
noncomputable section

abbrev Work (σ : Type) := Scratch × σ
abbrev Store (σ : Type) := Work σ × Work σ
abbrev Core (σ A : Type) := Effect σ (Input × A) Edges

variable {σ A : Type} {f : Core σ A}

def optimize (f : Core σ A) (x : Task A) (s : Work σ) : Edges × Work σ :=
  let u := prepare (x.1,x.2.1.2) s.1
  let v := f (u.1,x.2.2) s.2
  let w := recover v.1 u.2
  (w.1,w.2,v.2)

def solve (f : Core σ A) (x : Input × A × A) (s : Store σ) : Output × Store σ :=
  let u := optimize f (cardBonus x.1.2,x.1,x.2.1) s.1
  let v := optimize f (ordinary,x.1,x.2.2) s.2
  ((checkSize x.1.1 u.1,v.1),u.2,v.2)

def H (G : Graph) (c : Objective) (s : Work σ) := coreGraph G c s.1

theorem wellFormed (G : Graph) (c : Objective) (s : Work σ) : Normal (H G c s) :=
  normal _ _ _

theorem size (G : Graph) (c : Objective) (s : Work σ) :
    (H G c s).n ≤ 2*G.n ∧ (H G c s).m ≤ 4*G.m := target_size _ _ _

theorem optimize_best (G : Graph) (c : Objective) (a : A) (s : Work σ)
    (h : Cheapest (H G c s) (f ((H G c s).input,a) s.2).1) :
    Best G.edges (score c) (optimize f (c,G.input,a) s).1 :=
  recover_best (G:=G) (c:=c) (s:=s.1) h

def optimizer (p : Cmd ℝ f) : Cmd ℝ (optimize f) :=
  (onInput (arg.fst.pair arg.snd.fst.snd) Double.P.prepare.left).bind <|
    (onInput (arg.snd.pair arg.fst.snd.snd) p.right).seq Double.P.recover.left

def program (p : Cmd ℝ f) : Cmd ℝ (solve f) :=
  let mode := (atom (.flag true)).pair (arg.fst.snd.seq WM.Program.bonus)
  let other := (atom (.flag false)).pair (atom .zero)
  (onInput (mode.pair (arg.fst.pair arg.snd.fst)) (optimizer p).left).bind <|
  (onInput (other.pair (arg.fst.fst.pair arg.fst.snd.snd)) (optimizer p).right).bind <|
    .pure (((arg.fst.fst.fst.fst.pair arg.fst.snd).seq GM.P.checkSize).pair arg.snd)

theorem optimizer_time (p : Cmd ℝ f) (G : Graph) (c : Objective) (a : A) (s : Work σ)
    (h : Cheapest (H G c s) (f ((H G c s).input,a) s.2).1) :
    (optimizer p).time (c,G.input,a) s ≤
      p.time ((H G c s).input,a) s.2 + 5420*G.m + 700 := by
  have ht := Double.P.prepare_time G c s.1
  have hr := Double.P.recover_time (f ((H G c s).input,a) s.2).1 (prepare (c,G.edges) s.1).2
  have hl := h.1.toMatching.length_le.trans (size G c s).2
  unfold optimizer
  mirror_time
  have he : (prepare (c,G.edges) s.1).1 = (H G c s).input := rfl
  simp only [Graph.input] at he ⊢
  rw [he]
  simp only [Graph.input] at hr hl
  omega

def goodAt (p : Cmd ℝ f) (G : Graph) (a : A) (s : Work σ) (c : Objective) :=
  Cheapest (H G c s) (p.run ((H G c s).input,a) s.2).val.1

theorem run (p : Cmd ℝ f) (G : Graph) (a b : A) (s : Store σ)
    (h₁ : goodAt p G a s.1 (cardBonus G.edges)) (h₂ : goodAt p G b s.2 ordinary) :
    let r := (program p).run (G.input,a,b) s
    Correct G r.val.1 ∧ r.time ≤
      p.time ((H G (cardBonus G.edges) s.1).input,a) s.1.2 +
      p.time ((H G ordinary s.2).input,b) s.2.2 + 10900*G.m + 1600 := by
  simp only [goodAt,Cmd.value] at h₁ h₂
  have hx := optimize_best (f:=f) G _ a s.1 h₁
  have hy := optimize_best (f:=f) G _ b s.2 h₂
  refine ⟨?_,?_⟩
  · rw [Cmd.value]
    exact ⟨(cardBonus_correct hx).1,(cardBonus_correct hx).2,hy⟩
  · change (program p).time _ _ ≤ _
    have h₃ := optimizer_time p G _ a s.1 h₁
    have h₄ := optimizer_time p G _ b s.2 h₂
    have ht := WM.Program.bonus_time G.edges
    have hc := GM.P.checkSize_time G.n (optimize f (cardBonus G.edges,G.input,a) s.1).1
    have hl := hx.1.length_le
    unfold program
    mirror_time
    simp only [ordinary,cardBonus,Graph.input,Graph.m] at *
    omega

end
end GM.Reduction
