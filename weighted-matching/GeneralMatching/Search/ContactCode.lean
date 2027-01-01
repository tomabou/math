import GeneralMatching.Search.Contact

/-! 二進木への訪問印の保存と、両側からの照会。 -/
namespace GM.Search.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def beginAt : Code ℝ Search.beginAt := arg.pair ((atom .nil).pair (atom .empty))

def push : Code ℝ (fun x : ℕ × Cursor × Slab => Search.push x.1 x.2.1 x.2.2) :=
  let c := arg.snd.fst
  let a := arg.snd.snd
  let t := (arg.fst.pair (c.snd.snd.pair (c.fst.pair (c.snd.fst.unary .some)))).seq Trie.P.write
  a.snd.snd.snd.snd.pair ((a.binary c.snd.fst .cons).pair t)

def march : Code ℝ (fun x : ℕ × Cursor × Option Slab => Search.march x.1 x.2.1 x.2.2) :=
  caseOpt arg.snd.snd arg.snd.fst ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq push)

def final : Code ℝ (fun x : Duo => Search.final x.1 x.2) :=
  (arg.fst.fst.pair arg.fst.snd.fst).pair (arg.snd.fst.pair arg.snd.snd.fst)

def finish : Code ℝ Search.finish :=
  (arg.fst.fst.pair arg.fst.snd.rev).pair (arg.snd.fst.pair arg.snd.snd.rev)

abbrev Ask := ℕ × Duo × Hints

def proceed : Code ℝ (fun x : Ask =>
    Search.proceed x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  let r := arg.snd.snd
  let d := arg.snd.fst
  let a := (arg.fst.pair (d.fst.pair r.fst)).seq march
  let b := (arg.fst.pair (d.snd.pair r.snd)).seq march
  branch ((r.fst.unary .present).binary (r.snd.unary .present) .orB)
    (a.pair b).inl (d.seq final).inr

def contact : Code ℝ (fun x : Ask =>
    Search.contact x.1 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2) :=
  let d := arg.snd.fst
  let u := d.fst
  let v := d.snd
  let p := (arg.fst.pair (v.snd.snd.pair u.fst)).seq Trie.P.get
  let q := (arg.fst.pair (u.snd.snd.pair v.fst)).seq Trie.P.get
  let a := arg.fst.snd.fst.fst
  let b := arg.fst.snd.fst.snd
  branch (u.fst.binary v.fst .eqI) (d.seq final).inr
    (caseOpt p (caseOpt q proceed
      ((b.fst.pair arg.snd).pair (b.fst.pair b.snd.fst)).inr)
      ((a.fst.pair a.snd.fst).pair (a.fst.pair arg.snd)).inr)

theorem push_time (n : ℕ) (c : Cursor) (a : Slab) :
    push.time (n,c,a) ≤ 231*n+180 := by
  have := Trie.P.write_time (W:=ℝ) n c.1 c.2.2 (some c.2.1)
  unfold push; scalar_time; omega

theorem march_time (n : ℕ) (c : Cursor) (a : Option Slab) :
    march.time (n,c,a) ≤ 231*n+230 := by
  unfold march; scalar_time
  cases a with
  | none => simp only [Option.elim]; omega
  | some a => have := push_time n c a; simp only [Option.elim]; omega

theorem finish_time (z : Result) :
    finish.time z ≤ 19*Search.len z+60 := by
  have := rev_le (arg (Γ:=Result) (W:=ℝ)).fst.snd z
  have := rev_le (arg (Γ:=Result) (W:=ℝ)).snd.snd z
  unfold finish Search.len; scalar_time
  simp only [Nat.mul_add,snd,fst,arg,time_seq,time_atom,Op.steps] at *
  omega

theorem proceed_time (n : ℕ) (c d : Cursor) (a b : Option Slab) :
    proceed.time (n,(c,d),a,b) ≤ 462*n+610 := by
  have := march_time n c a
  have := march_time n d b
  unfold proceed final; scalar_time; split <;> omega

theorem contact_time (n : ℕ) (c d : Cursor) (a b : Option Slab) :
    contact.time (n,(c,d),a,b) ≤ 764*n+900 := by
  have := proceed_time n c d a b
  have := Trie.P.get_time (W:=ℝ) n c.1 d.2.2
  have := Trie.P.get_time (W:=ℝ) n d.1 c.2.2
  unfold contact final; scalar_time
  split
  · omega
  cases Trie.get n d.2.2 c.1 <;> cases Trie.get n c.2.2 d.1 <;> simp only [Option.elim] <;> omega

end
end GM.Search.P

