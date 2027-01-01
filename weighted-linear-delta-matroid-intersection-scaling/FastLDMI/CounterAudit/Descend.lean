import FastLDMI.CounterAudit.Threshold
import FastLDMI.Arms.DNS.Trim
import FastLDMI.Arms.DNS.Double

/-! Counter updates at failed thresholds and at each segment descent. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

variable [DecidableEq V] [Field K] [DecidableEq K]

def pair (a : ℕ) : Steps.Evaluation ℕ :=
  ⟨2*a,[.literal,.load,.arithmetic,.store]⟩

def doubled (B : Matrix V V K) (m : V → V) (v : V) (l : List V) :
    ℕ → ℕ → Tree V → Measured (Tree V × List V)
  | n,a,s =>
    let p := threshold B m v a l s
    match p.result.2,n with
    | some u,_ => ⟨(p.result.1,u),p.time+20⟩
    | none,0 => ⟨(p.result.1,[]),p.time+20⟩
    | none,b+1 =>
      let k := previous (b+1)
      let j := pair a
      let r := doubled B m v l k.value j.value p.result.1
      ⟨r.result,p.time+(11+k.events.length+j.events.length)+r.time⟩

theorem doubled_ok (B : Matrix V V K) (m : V → V) (v : V) (l : List V)
    (n a : ℕ) (s : Seg V) :
    doubled B m v l n a (encode s) = observe project (DNS.doubled B m v l n a s) := by
  induction n generalizing a s with
  | zero =>
    rw [doubled.eq_def,DNS.doubled.eq_def]
    simp only [threshold_ok,observe,project]
    cases (DNS.threshold B m v a l s).result.2 <;> rfl
  | succ n ih =>
    rw [doubled.eq_def,DNS.doubled.eq_def]
    simp only [threshold_ok,observe,project]
    cases (DNS.threshold B m v a l s).result.2 with
    | some u => rfl
    | none =>
      simp only [previous,Nat.add_sub_cancel,pair,ih]
      rfl

def repair (B : Matrix V V K) (l : List V) (n : ℕ) (c : Table V)
    (a b : Tree V) (t : ℕ) : Measured (Tree V) :=
  let w := fill B l a b
  ⟨.fork n c w.result a b,t+w.time+25⟩

theorem repair_ok (B : Matrix V V K) (l : List V) (n : ℕ) (c : Cells V)
    (a b : Seg V) (t : ℕ) :
    repair B l n (pack c) (encode a) (encode b) t =
      observe encode (Seg.repair B l n c a b t) := by
  rw [repair,fill_ok]
  rfl

def disable (B : Matrix V V K) (l : List V) : ℕ → Tree V → Measured (Tree V)
  | _,.leaf v _ => ⟨.leaf v false,6⟩
  | i,.fork n c _ a b =>
    if i < n then
      let p := disable B l i a
      repair B l n c p.result b p.time
    else
      let j := left i n
      let p := disable B l j.value b
      let w := fill B l a p.result
      ⟨.fork n c w.result a p.result,p.time+w.time+(20+j.events.length)⟩

theorem disable_ok (B : Matrix V V K) (l : List V) (i : ℕ) (s : Seg V) :
    disable B l i (encode s) = observe encode (s.disable B l i) := by
  induction s generalizing i with
  | leaf => rfl
  | fork n c f L R ih jh =>
    simp only [encode,disable,Seg.disable]
    split
    · simp only [ih,observe,repair_ok]
    · simp only [(left_ok i n).1,(left_ok i n).2,jh,observe,fill_ok]
      rfl

def trim (B : Matrix V V K) (l : List V) : List V → Tree V → Measured (Tree V)
  | [],s => ⟨s,4⟩
  | x::q,s =>
    let a := Coordinates.seek x l
    let b := disable B l a.result s
    let z := trim B l q b.result
    ⟨z.result,a.time+b.time+z.time+9⟩

theorem trim_ok (B : Matrix V V K) (l q : List V) (s : Seg V) :
    trim B l q (encode s) = observe encode (s.trim B l q) := by
  induction q generalizing s with
  | nil => rfl
  | cons x q ih =>
    simp only [trim,disable_ok,observe,ih]
    rfl

end Sizes
end
end FastLDMI.CounterAudit
