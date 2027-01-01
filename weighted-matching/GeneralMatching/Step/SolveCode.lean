import GeneralMatching.Step.Solve

/-! 一試行での輸送呼出しと費用。 -/
namespace GM

abbrev LineIn := (ℕ × ℕ × ℕ × ℕ) × Stage × Access × Edges × Coins.Row

namespace P
open WM WM.Machine WM.Machine.Code
noncomputable section

def palette : Code ℝ (fun x : LineIn =>
    GM.palette x.1.1 x.1.2.2.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let n := arg.fst.fst
  let b := (n.pair arg.snd.snd.snd.snd).seq noise
  (n.pair (arg.fst.snd.snd.fst.pair (arg.snd.fst.pair (arg.snd.snd.fst.pair
    (b.pair arg.snd.snd.snd.fst))))).seq colors

def formulas : Code ℝ (fun x : LineIn =>
    GM.formulas x.1.1 x.1.2.2.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  (arg.fst.fst.pair (arg.snd.snd.fst.pair (arg.snd.fst.fst.pair
    (palette.pair arg.snd.snd.snd.fst)))).seq constraints

def answer (p : Near.Plan) : Code ℝ (fun x : LineIn =>
    GM.answer p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let d := (arg.fst.fst.pair (arg.snd.snd.fst.pair (arg.snd.fst.fst.pair
    (arg.fst.snd.snd.snd.seq toWeight)))).seq target
  (arg.fst.fst.pair (arg.fst.snd.fst.pair (d.pair formulas))).seq (Twin.P.solve p)

def line (p : Near.Plan) : Code ℝ (fun x : LineIn =>
    GM.line p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  palette.pair (answer p)

variable {J : Graph} {n Q D : ℕ} {u : Stage} {s : Access} {w v : GM.Edges}
  {F : Tree} {G : Network} {K : Cycles} {T N : Nodes} {m : Marks.Market}
  {y : ℕ → ℝ} {t : ℕ → ℕ} {p : Near.Plan}
  (a : Launch J p n Q D u s w v F G K T N m y t) (x : Coins.Draw J)

include a

theorem palette_time :
    palette.time ((n,Q,J.n,D),u,s,v,Coins.row x) ≤ (5700*n+2300)*Q+560 := by
  have h := noise_time x n
  have e := colors_time n J.n u s (Coins.bank n (Coins.row x)) v
  have l := (a.current.counts a.limits.size).1
  have r := a.limits.slots
  have c := a.length
  have d := a.limits.digits
  have r1 := Nat.mul_le_mul_left n r
  have r2 := Nat.mul_le_mul d r
  have l1 := Nat.mul_le_mul_left n l
  have c1 := Nat.mul_le_mul_left n c
  unfold palette; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem formulas_time :
    formulas.time ((n,Q,J.n,D),u,s,v,Coins.row x) ≤ (6700*n+4100)*Q+860 := by
  have := palette_time a x
  have := constraints_time n s u.1 (GM.palette n J.n u s v (Coins.row x)) v
  have := a.root_count
  have l := (a.current.counts a.limits.size).1
  have c := a.length
  have := Nat.mul_le_mul_left n l
  have := Nat.mul_le_mul_left n c
  unfold formulas; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem answer_time :
    (answer p).time ((n,Q,J.n,D),u,s,v,Coins.row x) ≤
      Twin.cost p n + (7200*n+5100)*Q+1200 := by
  have := formulas_time a x
  have := toWeight_time (W:=ℝ) D
  have := target_time n s u.1 D
  have := (Twin.solve_spec a.good a.limits.big (a.feasible x)).2
  have := a.cap
  have c := a.root_count
  have l := (a.current.counts a.limits.size).1
  have := Nat.mul_le_mul_left n l
  have := Nat.mul_le_mul_left n c
  unfold answer; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

theorem line_time :
    (line p).time ((n,Q,J.n,D),u,s,v,Coins.row x) ≤
      Twin.cost p n + (12900*n+7400)*Q+1800 := by
  have := palette_time a x
  have := answer_time a x
  unfold line; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega

end
end P
end GM

