import FastLDMI.Blocking.Commit

/-! Inspect one cell of the current central matrix. A failed recursive
comparison merges two colours. A successful one executes B11 and emits
the whole path as an extension record. -/

namespace FastLDMI.Blocking.Root.Machine
open MM

variable {K : Type} [Field K] [DecidableEq K] {n k : ℕ} {s : Shape n}

abbrev Input (K : Type) (n k : ℕ) := Buffer K n n k × Flags n × Colours n × Duo n

open Term in
def test : Term K (Input K n k) Bool :=
  let a : Term K (Input K n k) (Buffer K n n k) := fst
  let l : Term K (Input K n k) (Flags n) := snd.left
  let c : Term K (Input K n k) (Colours n) := snd.right.left
  let x : Term K (Input K n k) (Fin n) := snd.right.right.left
  let y : Term K (Input K n k) (Fin n) := snd.right.right.right
  ((l.get x).both (l.get y)).both <|
    ((c.get x).neq (c.get y)).both (Buffer.read a x y).nz

open Term in
theorem test_val (b : Buffer K n n k) (l : Flags n) (c : Colours n) (u : Duo n) :
    test.val (b,l,c,u) = true ↔ l u.1 ∧ l u.2 ∧ c u.1 ≠ c u.2 ∧ Buffer.value b u.1 u.2 ≠ 0 := by
  simp [test,both,neq,Term.get,nz,Buffer.read_val,pipe,fst,snd,left,right,and_assoc]

open Term in
theorem test_work : (test (K := K) (n := n) (k := k)).work = 111+k*57 := by
  simp only [test,Buffer.read,both,neq,nz,Term.get,cell,mul,sub,sum,pipe,pair,fst,snd,left,right,up,
    work,Atom.work,Code.work,Nat.reduceAdd,loopCost]
  ring

def recolour (u : Machine K s) (c : s.Labels) (v : Colours n) : Machine K s :=
  {u with labels := c,top := v}

abbrev Output (K : Type) {n : ℕ} (s : Shape n) := Result (Machine K s × Option (Move s))

def attempt (g : Seed) (u : Machine K s) (i : Duo n) : Output K s :=
  let x := test.run (u.central,u.deck.flags,u.top,i)
  if x.value then
    let z := Compare.search u.deck u.labels i
    match z.value.2 with
    | none =>
      let j := (Probe.joinCode (K := K)).run (u.top,i)
      ⟨(u.recolour z.value.1 j.value,none),4+6+x.cost+1+3+z.cost+1+1+3+j.cost+1+6+1+2⟩
    | some a =>
      let v := commit g u z.value.1 i a
      ⟨(v.value,some (i,a)),4+6+x.cost+1+3+z.cost+1+1+4+v.cost+1+2+2+2⟩
  else ⟨(u,none),4+6+x.cost+1+1+2⟩

end FastLDMI.Blocking.Root.Machine
