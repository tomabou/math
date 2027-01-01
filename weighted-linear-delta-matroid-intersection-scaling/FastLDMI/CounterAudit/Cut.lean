import FastLDMI.CounterAudit.Descend
import FastLDMI.Arms.DNS.Cut

/-! The cut returns the updated segment with stored width fields ready for reuse. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

structure Split (V K : Type) where
  left : List V
  right : List V
  column : V → K
  root : Tree V

def splitViewOf (x : DNS.Fork V K) : Split V K := ⟨x.left,x.right,x.column,encode x.root⟩

variable [DecidableEq V] [Field K] [DecidableEq K]

def cut (B : Matrix V V K) (m : V → V) (xs : List V) (k : ℕ) (v : V)
    (l : List V) (s : Tree V) : Measured (Split V K) :=
  let a := doubled B m (l.headD v) l k 1 s
  let w := ordered l a.result.2
  let f := factor B w.result.1 w.result.2
  let t := trim B xs w.result.1 a.result.1
  ⟨⟨w.result.1,w.result.2,f.result,t.result⟩,a.time+w.time+f.time+t.time+30⟩

theorem cut_ok (B : Matrix V V K) (m : V → V) (xs : List V) (k : ℕ) (v : V)
    (l : List V) (s : Seg V) :
    cut B m xs k v l (encode s) = observe splitViewOf (DNS.cut B m xs k v l s) := by
  simp only [cut,doubled_ok,observe,project,trim_ok]
  rfl

end Sizes
end
end FastLDMI.CounterAudit
