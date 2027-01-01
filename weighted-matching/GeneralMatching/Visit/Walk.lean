import GeneralMatching.Visit.Count

/-! 走査の実行。残り節点がなくなると早期に終了する。 -/
namespace GM.Visit
open Finset WM Search Owner Alarm
noncomputable section

open WM.Machine
abbrev Input := (ℕ × ℕ) × Rings × List ℕ

def step (n : ℕ) (c : Rings) (x : Stack) : Stack ⊕ List ℕ :=
  x.1.head?.elim (.inr x.2) fun i => .inl (next i (ringAt n c i) x.1.tail x.2)

def trace (n k : ℕ) (c : Rings) (l : List ℕ) :=
  iterate (step n c) (2*k+1) (l,[])
def leaves (n k : ℕ) (c : Rings) (l : List ℕ) :=
  (trace n k c l).elim (fun _ => []) id

namespace P
open WM.Machine.Code

def ringAt : Code ℝ (fun x : ℕ × Rings × ℕ => Visit.ringAt x.1 x.2.1 x.2.2) := Trie.P.bucket

def next : Code ℝ (fun x : ℕ × Ports × Stack => Visit.next x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let p := arg.snd.fst
  let a := arg.snd.snd
  branch ((p.unary .head?).unary .present)
    (((p.seq Priority.P.verts).append a.fst).pair a.snd)
    (a.fst.pair (arg.fst.binary a.snd .cons))

def step : Code ℝ (fun x : Input × Stack => Visit.step x.1.1.1 x.1.2.1 x.2) :=
  let t := arg.fst.snd
  let n := arg.fst.fst.fst.fst
  let p := (n.pair (arg.fst.fst.snd.fst.pair arg.snd)).seq ringAt
  caseOpt (arg.snd.fst.unary .head?) arg.snd.snd.inr
    ((arg.snd.pair (p.pair ((t.fst.unary .tail).pair t.snd))).seq next).inl

def gas : Code ℝ (fun x : Input => 2*x.1.2+1) :=
  ((nat 2).binary arg.fst.snd .mulI).binary (atom .oneI) .plusI
def init : Code ℝ (fun x : Input => (x.2.2,([] : List ℕ))) :=
  arg.snd.snd.pair (atom .nil)
def trace : Code ℝ (fun x : Input => Visit.trace x.1.1 x.1.2 x.2.1 x.2.2) :=
  loop gas init step

def leaves : Code ℝ (fun x : Input => Visit.leaves x.1.1 x.1.2 x.2.1 x.2.2) :=
  caseSum trace (atom .nil) arg.snd

theorem next_time (i : ℕ) (p : Ports) (a : Stack) :
    next.time (i,p,a) ≤ 100*p.length+70 := by
  have := Priority.P.verts_time p
  have := append_le (Γ:=ℕ × Ports × Stack) (arg.snd.fst.seq Priority.P.verts) arg.snd.snd.fst (i,p,a)
  unfold next; scalar_time
  simp only [fst,snd,arg,time_seq,time_atom,Op.steps,verts_length] at *
  split <;> omega

theorem step_time (x : Input) (i : ℕ) (l r : List ℕ) :
    step.time (x,i::l,r) ≤ 151*x.1.1+100*(Visit.ringAt x.1.1 x.2.1 i).length+200 := by
  have := Trie.P.bucket_time x.1.1 x.2.1 i
  have := next_time i (Visit.ringAt x.1.1 x.2.1 i) (l,r)
  unfold step; scalar_time
  simp only [List.head?_cons,Option.elim,List.tail_cons,ringAt,Visit.ringAt] at *
  omega

theorem step_empty (x : Input) (r : List ℕ) : step.time (x,[],r) ≤ 30 := by
  unfold step; scalar_time; simp only [List.head?_nil,Option.elim]; omega

end P
end
end GM.Visit

