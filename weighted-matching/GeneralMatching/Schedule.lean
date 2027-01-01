import GeneralMatching.Phases
import GeneralMatching.Average
import Mathlib.Data.Nat.Log

/-!
# §1, §6　一つの実行に対する乱数表と制御

各行は独立なビットのリストのリスト。列数もビット数も入力の大きさで
決まる。内容を取り出すには Code の一セル操作または走査を要する。
`frozen` が立つと以後は更新せず、更新前の状態から探索に移る。
-/

namespace GM
open WM.Machine
noncomputable section
namespace Coins

def exponent (G : Graph) := 12 + Nat.clog 2 (G.m + G.n + 2)
def radius (G : Graph) := 2^(exponent G)
def digits (G : Graph) := 40*exponent G
abbrev Slots (G : Graph) := Fin (2*G.n + G.m)
abbrev Word (G : Graph) := Fin (digits G) → Bool
abbrev Draw (G : Graph) := Slots G → Word G
abbrev Table (G : Graph) := Fin (Phase.fuel G.n) → Draw G
abbrev Row := List (List Bool)
abbrev Tape := List Row

def row {G : Graph} (r : Draw G) : Row := rows List.ofFn r
def tape {G : Graph} (t : Table G) : Tape := rows row t

theorem radius_lower (G : Graph) : 4096*(G.m + G.n + 2) ≤ radius G := by
  rw [radius,exponent,pow_add]
  exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)

theorem radius_upper (G : Graph) : radius G < 8192*(G.m+G.n+2) := by
  have hs := Nat.pow_pred_clog_lt_self (b:=2) (x:=G.m+G.n+2) (by decide) (by omega)
  have hc := Nat.le_pow_clog (b:=2) (by decide) (G.m+G.n+2)
  have hp : 0 < Nat.clog 2 (G.m+G.n+2) := by
    by_contra! hz
    rw [show Nat.clog 2 (G.m+G.n+2)=0 by omega, pow_zero] at hc
    omega
  rw [radius,exponent,pow_add]
  generalize Nat.clog 2 (G.m+G.n+2) = q at *
  cases q with
  | zero => contradiction
  | succ q =>
    rw [pow_succ]
    simp only [Nat.pred_succ] at hs
    omega

theorem word_count (G : Graph) : Fintype.card (Word G) = radius G ^ 40 := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,radius,← pow_mul,digits,mul_comm]

end Coins

namespace Schedule
open Coins
open WM.Machine.Code
open WM.Machine.Cmd (onInput)

/-- k, d, algorithm data. The number of marks is a ghost quantity. -/
abbrev Control (X : Type) := ℕ × ℕ × X
abbrev Status (X : Type) := Bool × Control X
abbrev Update (X : Type) := Input × Control X × Row
abbrev Call (X : Type) := Input × Status X × Row

structure Kernel (X σ : Type) where
  init : Effect σ Input X
  attempt : Effect σ (Update X) (Option (ℕ × X))
  finish : Effect σ (Input × Control X) Edges
  startCode : Cmd ℝ init
  updateCode : Cmd ℝ attempt
  endCode : Cmd ℝ finish

variable {X σ : Type}

def first (n : ℕ) (x : X) : Status X := (false,n,n,x)
def idle (n : ℕ) (u : Status X) : Bool := u.1 || decide (u.2.1 * u.2.1 ≤ n)
def advance (a : Control X) (z : Option (ℕ × X)) : Status X :=
  z.elim (true,a) (fun b => (false, Phase.next a.1 b.1, b))

def body (K : Kernel X σ) (i : Call X) (s : σ) : Status X × σ :=
  if idle i.1.1 i.2.1 then (i.2.1,s)
  else
    let v := K.attempt (i.1,i.2.1.2,i.2.2) s
    (advance i.2.1.2 v.1,v.2)

def loop (K : Kernel X σ) (i : Input × Tape) (s : σ) : Status X × σ :=
  let a := K.init i.1 s
  i.2.foldl (fun x r => body K (i.1,x.1,r) x.2) (first i.1.1 a.1,a.2)

def solve (K : Kernel X σ) : Reduction.Core σ Tape :=
  fun i s =>
    let u := loop K i s
    K.finish (i.1,u.1.2) u.2

namespace P

def next : Code ℝ (fun x : ℕ × ℕ => Phase.next x.1 x.2) :=
  (branch (((nat 2).binary arg.snd .mulI).binary arg.fst .leI) arg.snd arg.fst).castFun
    (by intro x; simp [Phase.next])

def advance : Code ℝ (fun x : Control X × Option (ℕ × X) => Schedule.advance x.1 x.2) :=
  caseOpt arg.snd ((atom (.flag true)).pair arg.fst)
    ((atom (.flag false)).pair (((arg.fst.fst.fst.pair arg.snd.fst).seq next).pair arg.snd))

def idle : Code ℝ (fun i : Call X => Schedule.idle i.1.1 i.2.1) :=
  arg.snd.fst.fst.binary
    ((arg.snd.fst.snd.fst.binary arg.snd.fst.snd.fst .mulI).binary arg.fst.fst .leI) .orB

def body (K : Kernel X σ) : Cmd ℝ (Schedule.body K) :=
  (.branch idle (.pure arg.snd.fst)
    ((onInput (arg.fst.pair (arg.snd.fst.snd.pair arg.snd.snd)) K.updateCode).bind
      (.pure ((arg.fst.snd.fst.snd.pair arg.snd).seq advance))))

def first : Code ℝ (fun x : (Input × Tape) × X => Schedule.first x.1.1.1 x.2) :=
  (atom (.flag false)).pair (arg.fst.fst.fst.pair (arg.fst.fst.fst.pair arg.snd))

def loop (K : Kernel X σ) : Cmd ℝ (Schedule.loop K) :=
  (onInput arg.fst K.startCode).bind <|
    .scan arg.fst.snd first
      (onInput (arg.fst.fst.fst.pair arg.snd) (body K))

def program (K : Kernel X σ) : Cmd ℝ (Schedule.solve K) :=
  (loop K).bind <| onInput (arg.fst.fst.pair arg.snd.snd) K.endCode

theorem advance_time (x : Control X) (o : Option (ℕ × X)) :
    advance.time (x,o) ≤ 75 := by
  unfold advance next
  rw [time_caseOpt]
  mirror_time
  cases o <;> simp only [Option.elim]
  · omega
  · split <;> omega

theorem idle_time (i : Call X) : idle.time i ≤ 45 := by
  unfold idle
  scalar_time; omega

theorem body_idle (K : Kernel X σ) (i : Call X) (s : σ)
    (h : Schedule.idle i.1.1 i.2.1) : (body K).time i s ≤ 55 := by
  have := idle_time i
  rw [body,Cmd.time_branch,if_pos h]
  mirror_time; omega

theorem body_active (K : Kernel X σ) (i : Call X) (s : σ)
    (h : ¬Schedule.idle i.1.1 i.2.1) :
    (body K).time i s ≤ K.updateCode.time (i.1,i.2.1.2,i.2.2) s + 185 := by
  have := idle_time i
  have ha := advance_time i.2.1.2 (K.attempt (i.1,i.2.1.2,i.2.2) s).1
  rw [body,Cmd.time_branch,if_neg h]
  mirror_time; omega

end P
end Schedule
end
end GM
