import GeneralMatching.Bits.Invariance.Reduction
import GeneralMatching.Fresh.Execute

/-! 両方の計算で参照するビットが同じなら、読み込む表も算術記録も同じになる。 -/
namespace GM.Fresh
open WM.Machine WM.Machine.Code
noncomputable section

private theorem scan_trace {Γ A B : Type} {l : Γ → List A} {g : Reading Stream (Γ × A) B}
    (ls : Code ℝ l) (body : Cmd ℝ (reading g)) (x : Γ) {a b : Stream}
    (p : ∀ u ∈ l x, g (x,u) a = g (x,u) b ∧ body.trace (x,u) a = body.trace (x,u) b) :
    (l x).map (fun u => g (x,u) a) = (l x).map (fun u => g (x,u) b) ∧
      (Cmd.readMap ls body).trace x a = (Cmd.readMap ls body).trace x b :=
  ⟨List.map_congr_left (fun i h => (p i h).1),Cmd.trace_readMap ls body x p⟩

theorem read_trace (J : Graph) {a b : Stream} (e : cells J a = cells J b) :
    P.read.trace (shape J.input) a = P.read.trace (shape J.input) b := by
  rw [shape_eq]
  let x := (Phase.fuel J.n,2*J.n+J.m,Coins.digits J)
  refine Cmd.trace_readMap (b:=row) (arg.fst.seq range) P.row x ?_
  intro i hi
  refine scan_trace (g:=word) (arg.fst.snd.fst.seq range) P.word (x,i) (a:=a) (b:=b) ?_
  intro j hj
  refine scan_trace (g:=bit) (arg.fst.fst.snd.snd.seq range) P.bit ((x,i),j) (a:=a) (b:=b) ?_
  intro k hk
  constructor
  · exact congrFun (congrFun (congrFun e ⟨i,List.mem_range.mp hi⟩)
      ⟨j,List.mem_range.mp hj⟩) ⟨k,List.mem_range.mp hk⟩
  · simp only [P.bit,Cmd.trace_onInput,Cmd.trace_read]

variable {X : Type} {K : Schedule.Kernel X Unit} {G : Graph} {ε C : ℝ}

theorem core_trace (K : Schedule.Kernel X Unit) (J : Graph)
    {a b : Stream} (e : cells J a = cells J b) :
    (P.core K).trace (J.input,false) ((),a) = (P.core K).trace (J.input,false) ((),b) := by
  have ht := read_trace J e
  have hr := (read_same J e).1
  simp only [P.core,Cmd.trace_bind,Cmd.trace_onInput,Cmd.trace_left,
    Cmd.trace_right,reading,ht,hr]

theorem independent_trace (l : Verified ε C K (perfectSide G))
    (r : Verified ε C K (freeSide G)) (s t : Scratch) {a b a' b' : Stream}
    (e : cells (perfectSide G) a = cells (perfectSide G) a')
    (f : cells (freeSide G) b = cells (freeSide G) b') :
    (P.program K).trace G.input (state s a b) =
      (P.program K).trace G.input (state t a' b') := by
  have l' := core_same K _ e
  have r' := core_same K _ f
  have lt := core_trace K _ e
  have rt := core_trace K _ f
  unfold perfectSide normalized at l' lt
  unfold freeSide normalized at r' rt
  rw [Reduction.H_eq G _ default (state s a b).1] at l' lt
  rw [Reduction.H_eq G _ default (state s a b).2] at r' rt
  have h := Reduction.program_trace (P.core K) (s:=state s a b) (state t a' b')
    l' r' lt rt (l.at s.1 a) (r.at s.2 b)
  simp only [P.program,Cmd.trace_onInput,h]

end
end GM.Fresh

