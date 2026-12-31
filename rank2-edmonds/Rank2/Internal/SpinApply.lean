import Rank2.Internal.SpinTravel

/-! Evaluation of either shift in quadratic time. Even with repeated
slots, each full surface cell is obtained by shifting one chart. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Surface Frag

variable {m d h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}
    {s : Fin 6 → Fin m} {r : Directory m} {u v t : K}
    {c : Fin samples → K} {M : Surface m K}

abbrev Control := Both Scalar Move
abbrev Device := Both Scalar Payload

def deltas (b : Bool) : Code Control (Point 2) :=
  .tab fun i => if i = 0 then .mul .fst (.seq .snd .fst)
    else if b then .mul .fst (.seq .snd .snd) else .lit false

theorem deltas_ok (u v t : K) (b : Bool) : val (deltas b) (t,u,v) = values u v t b := by
  funext i; fin_cases i <;> cases b <;> rfl

def evaluator (b : Bool) : Code Device (Face 8) :=
  let X := Sheet.view (Code.seq .snd .snd : Code Device (Face 8))
  let Y := Sheet.raised X 5 (.mul .fst (.seq (.seq .snd .fst) .fst))
  .matrix (if b then Sheet.raised Y 4 (.mul .fst (.seq (.seq .snd .fst) .snd)) else Y)

theorem evaluator_ok (Y : Surface 8 K) (u v t : K) (b : Bool) :
    val (evaluator b) (t,(u,v),Y) = turn Y slots u v t b := by
  let X := Sheet.view (Code.seq .snd .snd : Code Device (Face 8))
  let p := (Code.mul .fst (.seq (.seq .snd .fst) .fst) : Code Device Scalar)
  let q := (Code.mul .fst (.seq (.seq .snd .fst) .snd) : Code Device Scalar)
  let y : Device K := (t,(u,v),Y)
  cases b
  · rw [evaluator,val_matrix]
    exact Sheet.ev_raised X p 5 y
  · rw [evaluator,val_matrix]
    change ev (Sheet.raised (Sheet.raised X 5 p) 4 q) y = _
    rw [Sheet.ev_raised,Sheet.ev_raised]
    rfl

def site (o : Fin m) : Ax m → Fin m
  | none => o
  | some i => i.1

def place (i : Fin 8) : Ax m → Ax 8 := Option.map fun q => (i,q.2)

omit [DecidableEq K] in
theorem part_turn (M : Surface m K) (s : Fin 6 → Fin m) (u v t : K)
    (b : Bool) (i j : Fin m) :
    turn (M.part (eight s i j)) slots u v t b =
      (turn M s u v t b).part (eight s i j) := by
  cases b <;> simp only [turn,step₂,step₁,Bool.false_eq_true,ite_false,ite_true,part_update] <;> rfl

omit [Field K] [DecidableEq K] in
theorem cell_eq (M : Surface m K) (s : Fin 6 → Fin m) (o : Fin m) (i j : Ax m) :
    (M.part (eight s (site o i) (site o j))) (place 6 i) (place 7 j) = M i j := by
  cases i <;> cases j <;> rfl

def shifted (o : Fin m) (e : Fin samples) (b : Bool) (i j : Ax m) :
    Code (Buffer d m) Scalar :=
  let L := chart (sights d m) (site o i) (site o j)
  let X := Code.pair (.atIdx .snd e) (.pair (.seq .fst .snd) L)
  .get (X.seq (evaluator b)) (place 6 i) (place 7 j)

def unitW (b : Bool) := 2 + chartW + cap (evaluator b) + 4
def shiftH (h : ℕ) (b : Bool) := max h (cap (evaluator b) * (h+1))

theorem shifted_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (s : Fin 6 → Fin m) (r : Directory m) (hc : Low g h (Point samples) c)
    (o : Fin m) (e : Fin samples) (B : Bool) (i j : Ax m) :
    Cost g (shifted o e B i j) (basis z a C b s r u v,c)
      (turn (initial a C b) s u v (c e) B i j) (unitW B) (shiftH h B) := by
  let y := basis z a C b s r u v
  have hp := Peek.fst (A := Basis d m) (B := Point samples) g y c
  have ht := (Cost.snd (A := Basis d m) y hc).get e
  have hy := ht.pair ((hp.right.cost hv).pair (chart_ok hi hp.left.left (site o i) (site o j)))
  rw [zero_add,max_self,max_self] at hy
  have hh := hy.fixed (evaluator B)
  rw [evaluator_ok,part_turn] at hh
  have hr := hh.cell (place 6 i) (place 7 j)
  rw [cell_eq] at hr
  exact hr

def adjust (e : Fin samples) (B : Bool) : Code (Buffer d m) (Point m) :=
  let w : Code (Buffer d m) (Sites m) := .seq (sights d m) .snd
  let q := Code.seq (.pair (.atIdx .snd e) (.seq .fst .snd)) (deltas B)
  Read.scatter ![w.atIdx 5,w.atIdx 4] q

def adjustW (m : ℕ) (B : Bool) := Read.scatterW m 2 (2 + cap (deltas B))
def adjustH (h : ℕ) (B : Bool) := Read.scatterH 2 (max h (cap (deltas B) * (h+1)))

theorem adjust_ok (_hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (s : Fin 6 → Fin m) (r : Directory m) (hc : Low g h (Point samples) c)
    (e : Fin samples) (B : Bool) :
    Cost g (adjust e B) (basis z a C b s r u v,c)
      (shifts s u v (c e) B) (adjustW m B) (adjustH h B) := by
  let y := basis z a C b s r u v
  have hp := Peek.fst (A := Basis d m) (B := Point samples) g y c
  have ht := (Cost.snd (A := Basis d m) y hc).get e
  have hy := ht.pair (hp.right.cost hv)
  rw [max_self] at hy
  have hh := hy.fixed (deltas B)
  rw [deltas_ok] at hh
  let w : Code (Buffer d m) (Sites m) := .seq (sights d m) .snd
  have hs := hp.left.left.right.cost (h := 0) (fun _ => trivial)
  have he : Addresses g ![w.atIdx 5,w.atIdx 4] (y,c) (sites s) := by
    intro j
    fin_cases j
    · exact (hs.get 5).weaken (by decide) le_rfl
    · exact (hs.get 4).weaken (by decide) le_rfl
  exact Read.scatter_ok he hh

abbrev Change (m : ℕ) := Both (Point m) (Face m)

def changeF (d : ℕ) (o : Fin m) (e : Fin samples) (B : Bool) :
    Code (Buffer d m) (Change m) :=
  .pair (adjust e B) (.matrix (shifted o e B))

def changeW (m : ℕ) (B : Bool) := adjustW m B + Dense.area m (unitW B)
def changeH (h : ℕ) (B : Bool) := max (adjustH h B) (shiftH h B)

theorem change_ok (hi : Setup g h z a C b) (hv : Low g h Move (u,v))
    (s : Fin 6 → Fin m) (r : Directory m) (hc : Low g h (Point samples) c)
    (o : Fin m) (e : Fin samples) (B : Bool) :
    Cost g (changeF d o e B) (basis z a C b s r u v,c)
      (shifts s u v (c e) B,turn (initial a C b) s u v (c e) B) (changeW m B) (changeH h B) := by
  rw [changeW,← Dense.area_eq]
  exact (adjust_ok hi hv s r hc e B).pair (Cost.matrix (shifted_ok hi hv s r hc o e B))

end Rank2.Internal.Sack.Spin
