import FastLDMI.CounterAudit.Parts
import FastLDMI.Arms.DNS.Prepare

/-! Build the actual segment tree with row sizes and child widths. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

inductive Tree (V : Type)
  | leaf (v : V) (on : Bool)
  | fork (width : ℕ) (c : Table V) (f : V → Option V) (l r : Tree V)

def encode : Seg V → Tree V
  | .leaf x b => .leaf x b
  | .fork m c f l r => .fork m (pack c) f (encode l) (encode r)

variable [Field K] [DecidableEq K]

def probe (B : Matrix V V K) (i : V) : Tree V → Measured (Option V)
  | .leaf x b => Seg.probe B i (.leaf x b)
  | .fork _ _ f _ _ => ⟨f i,6⟩

theorem probe_ok (B : Matrix V V K) (i : V) (a : Seg V) :
    probe B i (encode a) = Seg.probe B i a := by cases a <;> rfl

variable [DecidableEq V]

def fill (B : Matrix V V K) (l : List V) (a b : Tree V) :=
  scatter (fun _ => none) (fun i =>
    let w := probe B i a
    let z := probe B i b
    ⟨prefer w.result z.result,w.time+z.time+8⟩) l

theorem fill_ok (B : Matrix V V K) (l : List V) (a b : Seg V) :
    fill B l (encode a) (encode b) = Seg.fill B l a b := by
  simp only [fill,probe_ok]
  rfl

def bud (x : V) (l : List V) : Measured (Tree V) := ⟨.leaf (l.headD x) true,9⟩

omit [DecidableEq V] in
theorem bud_ok (x : V) (l : List V) : bud x l = observe encode (Seg.bud x l) := rfl

/-- Inspect the first two tags before the split. Each half is
passed as a list. The left width comes from the returned header. -/
def prepare (B : Matrix V V K) (l : List V) (x : V) : ℕ → List V → Measured (Tree V)
  | 0,r => bud x r
  | n+1,r =>
    if many r then
      let p := bisect r r
      let a := prepare B l x n p.result.1.data
      let b := prepare B l x n p.result.2
      let w := fill B l a.result b.result
      let c := base l
      ⟨.fork p.result.1.size c.result w.result a.result b.result,
        p.time+a.time+b.time+w.time+c.time+Seg.rootFee⟩
    else bud x r

theorem prepare_ok (B : Matrix V V K) (l : List V) (x : V) (n : ℕ) (r : List V) :
    prepare B l x n r = observe encode (Seg.prepare B l x n r) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [prepare,Seg.prepare,many_ok]
    split
    · simp only [bisect_ok,splitView,base_ok,ih,observe,fill_ok,view,encode]
    · exact bud_ok x r

end Sizes
end
end FastLDMI.CounterAudit
