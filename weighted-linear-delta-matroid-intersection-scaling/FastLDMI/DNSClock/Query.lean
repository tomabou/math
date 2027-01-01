import FastLDMI.CounterAudit.Collect
import FastLDMI.CounterAudit.Descend

namespace FastLDMI.DNSClock
open Arms Arms.DNS CounterAudit
open CounterAudit.Sizes
open FastLDMI.Arms.Dag (Measured)

noncomputable section
variable {V K : Type} [Field K] [DecidableEq K] [DecidableEq V]

/-! Segment queries with stored sizes. The early return and the join take only data.
The caller adds exactly the time of the calls it actually made. -/

section

def standby (s : Sizes.Tree V) : Answer V := ⟨(s,⟨[],0⟩),11⟩

/-- Only the empty/nonempty distinction is needed at this site. -/
def headRecord (c : Table V) (i j : V) : List V → Measured (Table V)
  | [] =>
    let z := Sizes.fuse c i j
    ⟨z.result,z.time+5⟩
  | _::_ => ⟨c,4⟩

theorem by_head (c : Cells V) (i j : V) (l : List V) :
    headRecord (pack c) i j l = observe pack (Seg.record c i j l.length) := by
  rw [←Sizes.record_ok]
  cases l <;> rfl

/-- The output of the concatenation carries its size. The counter is
updated during concatenation, as proved by Sizes.paste_ok. -/
def finish (m : ℕ) (c : Table V) (f : V → Option V) (i j : V)
    (a z : Sizes.Tree V × Sized V) : Answer V :=
  let u := Sizes.paste z.2 a.2.data
  let w := Sizes.record c i j u.result.size
  ⟨(.fork m w.result f a.1 z.1,u.result),u.time+w.time+43⟩

theorem finish_head (m : ℕ) (c : Cells V) (f : V → Option V) (i j : V)
    (a z : Seg V × List V) :
    finish m (pack c) f i j (out a) (out z) =
      let u := Sizes.paste (view z.2) a.2
      let w := headRecord (pack c) i j u.result.data
      ⟨(.fork m w.result f (encode a.1) (encode z.1),u.result),u.time+w.time+43⟩ := by
  simp only [finish,out]
  rw [show (view a.2).data = a.2 from rfl,Sizes.paste_ok]
  simp only [observe,view,by_head,Sizes.record_ok]

def collect (B : Matrix V V K) (i j : V) (c : K) : ℕ → Sizes.Tree V → Answer V
  | b,.leaf x on => Sizes.leaf B i j c b x on
  | b,.fork m C f L R =>
    if b = 0 then standby (.fork m C f L R) else
    let p := Sizes.test B C f i j c
    if p.result then
      let r := standby (.fork m C f L R)
      ⟨r.result,p.time+r.time⟩
    else
      let a := collect B i j c b L
      let k := Sizes.left b a.result.2.size
      let z := collect B i j c k.value R
      let u := finish m C f i j a.result z.result
      ⟨u.result,p.time+a.time+k.events.length+z.time+u.time⟩

theorem collect_eq (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (s : Sizes.Tree V) :
    collect B i j c b s = Sizes.collect B i j c b s := by
  induction s generalizing b with
  | leaf => rfl
  | fork m C f L R lh rh =>
    simp only [collect,Sizes.collect]
    split
    · rfl
    split
    · rfl
    simp only [lh,rh,finish,Sizes.finish]
    congr 1
    omega

theorem collect_ok (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (s : Seg V) :
    collect B i j c b (encode s) = observe out (s.collect B i j c b) := by
  rw [collect_eq,Sizes.collect_ok]

end

/-! Replacing the disabled child and recomputing the parent table. The count of
that child remains local to the descending program, never an argument to repair. -/

section

def repair (B : Matrix V V K) (l : List V) (n : ℕ) (c : Table V)
    (a b : Sizes.Tree V) : Measured (Sizes.Tree V) :=
  let w := Sizes.fill B l a b
  ⟨.fork n c w.result a b,w.time+20⟩

def disable (B : Matrix V V K) (l : List V) : ℕ → Sizes.Tree V → Measured (Sizes.Tree V)
  | _,.leaf v _ => ⟨.leaf v false,6⟩
  | i,.fork n c _ a b =>
    if i < n then
      let p := disable B l i a
      let r := repair B l n c p.result b
      ⟨r.result,5+p.time+r.time⟩
    else
      let j := Sizes.left i n
      let p := disable B l j.value b
      let r := repair B l n c a p.result
      ⟨r.result,j.events.length+p.time+r.time⟩

theorem disable_eq (B : Matrix V V K) (l : List V) (i : ℕ) (s : Sizes.Tree V) :
    disable B l i s = Sizes.disable B l i s := by
  induction s generalizing i with
  | leaf => rfl
  | fork n c f a b ih jh =>
    simp only [disable,Sizes.disable,ih,jh,repair,Sizes.repair]
    split <;> congr 1 <;> omega

theorem disable_ok (B : Matrix V V K) (l : List V) (i : ℕ) (s : Seg V) :
    disable B l i (encode s) = observe encode (s.disable B l i) := by
  rw [disable_eq,Sizes.disable_ok]

def trim (B : Matrix V V K) (l : List V) :
    List V → Sizes.Tree V → Measured (Sizes.Tree V)
  | [],s => ⟨s,4⟩
  | x::q,s =>
    let a := Coordinates.seek x l
    let b := disable B l a.result s
    let z := trim B l q b.result
    ⟨z.result,a.time+b.time+z.time+9⟩

theorem trim_eq (B : Matrix V V K) (l q : List V) (s : Sizes.Tree V) :
    trim B l q s = Sizes.trim B l q s := by
  induction q generalizing s with
  | nil => rfl
  | cons x q ih => simp only [trim,Sizes.trim,disable_eq,ih]

end

end
end FastLDMI.DNSClock
