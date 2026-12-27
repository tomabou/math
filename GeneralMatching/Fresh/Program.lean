import GeneralMatching.Fresh.Read
import GeneralMatching.Fresh.Shape
import GeneralMatching.Scratch
import GeneralMatching.Scan

/-!
乱数源は各目的につき Bool を格納する配列一つ。
表の寸法、読取り、各試行、仕上げの実行を一つの Cmd に含める。
-/
namespace GM.Fresh
open WM WM.Machine WM.Machine.Code
noncomputable section

abbrev Source := Unit × Stream
abbrev Memory := Reduction.Store Source
abbrev Scratch := Double.Scratch × Double.Scratch

def state (s : Scratch) (a b : Stream) : Memory := ((s.1,(),a),s.2,(),b)

variable {X : Type} (K : Schedule.Kernel X Unit)

def core : Reduction.Core Source Bool :=
  fun i s =>
    let x := Schedule.solve K (i.1,read (shape i.1) s.2) s.1
    (x.1,x.2,s.2)

def solve : Effect Memory GM.Input GM.Output :=
  fun i => Reduction.solve (core K) (i,false,false)

namespace P

def core : Cmd ℝ (Fresh.core K) :=
  (Cmd.onInput (arg.fst.seq shape) read.right).bind
    (Cmd.onInput (arg.fst.fst.pair arg.snd) (Schedule.P.program K).left)

def program : Cmd ℝ (Fresh.solve K) :=
  Cmd.onInput (f:=fun i : GM.Input => (i,false,false)) (arg.pair ((atom (.flag false)).pair (atom (.flag false))))
    (Reduction.program (core K))

theorem core_time (x : GM.Input) (s : Source) :
    (core K).time (x,false) s ≤
      (Schedule.P.program K).time (x,Fresh.read (Fresh.shape x) s.2) s.1 +
      shape.time x + read.time (Fresh.shape x) s.2 + 70 := by
  unfold core; mirror_time; omega

theorem program_time (x : GM.Input) (s : Memory) :
    (program K).time x s =
      (Reduction.program (core K)).time (x,false,false) s + 9 := by
  unfold program; mirror_time; omega

end P

theorem shape_eq (J : Graph) :
    shape J.input = (Phase.fuel J.n,2*J.n+J.m,Coins.digits J) := rfl

theorem core_value (J : Graph) (s : Source) :
    ((P.core K).run (J.input,false) s).val.1 =
      ((Schedule.P.program K).run (J.input,Coins.tape (cells J s.2)) s.1).val.1 := by
  simp only [Cmd.value,core,shape_eq,read_eq]


private theorem scan_eq {Γ A B : Type} {l : Γ → List A} {g : Reading Stream (Γ × A) B}
    (ls : Code ℝ l) (body : Cmd ℝ (reading g)) (x : Γ) {a b : Stream}
    (p : ∀ u ∈ l x, g (x,u) a = g (x,u) b ∧ body.time (x,u) a = body.time (x,u) b) :
    (l x).map (fun u => g (x,u) a) = (l x).map (fun u => g (x,u) b) ∧
      (Cmd.readMap ls body).time x a = (Cmd.readMap ls body).time x b :=
  ⟨List.map_congr_left (fun i h => (p i h).1),Cmd.readMap_eq ls body x p⟩

/-- 表に属さないビットは答えにも読取りの所要時間にも影響しない。 -/
theorem read_same (J : Graph) {a b : Stream} (e : cells J a = cells J b) :
    read (shape J.input) a = read (shape J.input) b ∧
      P.read.time (shape J.input) a = P.read.time (shape J.input) b := by
  rw [shape_eq]
  let x := (Phase.fuel J.n,2*J.n+J.m,Coins.digits J)
  refine scan_eq (g:=row) (arg.fst.seq range) P.row x (a:=a) (b:=b) ?_
  intro i hi
  refine scan_eq (g:=word) (arg.fst.snd.fst.seq range) P.word (x,i) (a:=a) (b:=b) ?_
  intro j hj
  refine scan_eq (g:=bit) (arg.fst.fst.snd.snd.seq range) P.bit ((x,i),j) (a:=a) (b:=b) ?_
  intro k hk
  constructor
  · exact congrFun (congrFun (congrFun e ⟨i,List.mem_range.mp hi⟩)
      ⟨j,List.mem_range.mp hj⟩) ⟨k,List.mem_range.mp hk⟩
  · unfold P.bit; rw [Cmd.time_onInput,Cmd.time_onInput,Cmd.time_read,Cmd.time_read]

theorem core_same (J : Graph) {a b : Stream} (e : cells J a = cells J b) :
    Reduction.EqualAt (P.core K) J.input false ((),a) ((),b) := by
  obtain ⟨same,t⟩ := read_same J e
  constructor
  · rw [core_value,core_value]; dsimp only; rw [e]
  · unfold P.core; mirror_time; rw [same,t]

end
end GM.Fresh
