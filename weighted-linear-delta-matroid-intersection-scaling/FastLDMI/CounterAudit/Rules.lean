import FastLDMI.CounterAudit.Collect
import FastLDMI.Arms.DNS.High
import FastLDMI.Arms.DNS.Low

/-! Read stored row headers for both sparse and dense segment tests. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

abbrev Service (V : Type) := Measured (Tree V × Option (Pin V))

def project {V A : Type} (p : Seg V × A) := (encode p.1,p.2)

structure Rules (V : Type) where
  init : V → Tree V → Service V
  check : V → V → Tree V → Service V

structure Match (d : Rules V) (e : Operations V) : Prop where
  init : ∀ i s, d.init i (encode s) = observe project (e.seed i s)
  check : ∀ i j s, d.check i j (encode s) = observe project (e.compare i j s)

def rows (a : V → List V) := fun i => view (a i)

def ptr (a : V → Sized V) := fun i => (a i).data

def highSeed (n : ℕ) (m : V → V) (a : V → Sized V) (i : V) (t : Tree V) : Service V :=
  ⟨(t,some (opening m (ptr a) i (decide (2*n < (a i).size)))),20⟩

theorem highSeed_ok (n : ℕ) (m : V → V) (a : V → List V) (i : V) (t : Seg V) :
    highSeed n m (rows a) i (encode t) = observe project (DNS.highSeed n m a i t) := rfl

variable [Field K] [DecidableEq K] [DecidableEq V]

def highCompare (B : Matrix V V K) (a : V → Sized V) (n : ℕ) (i j : V)
    (s : Tree V) : Service V :=
  let v := vote B i j (a j).data
  let r := collect B i j v.result.1 (n+1) s
  ⟨(r.result.1,if n < r.result.2.size then none else some ⟨some j,r.result.2.data⟩),
    v.time+r.time+24⟩

theorem highCompare_ok (B : Matrix V V K) (a : V → List V) (n : ℕ) (i j : V) (s : Seg V) :
    highCompare B (rows a) n i j (encode s) =
      observe project (DNS.highCompare B a n i j s) := by
  simp only [highCompare,collect_ok]
  rfl

def high (B : Matrix V V K) (m : V → V) (a : V → Sized V) (n : ℕ) : Rules V :=
  ⟨highSeed n m a,highCompare B a n⟩

theorem high_ok (B : Matrix V V K) (m : V → V) (a : V → List V) (n : ℕ) :
    Match (high B m (rows a) n) (highOps B m a n) :=
  ⟨highSeed_ok n m a,highCompare_ok B a n⟩

def lowSeed (B : Matrix V V K) (r : V → Bool) (F : V → Stamp V)
    (m : V → V) (a : V → Sized V) (i : V) (s : Tree V) : Service V :=
  ⟨(s,if r i then none else
    some (opening m (ptr a) i ((F i).seen && decide (B i (F i).parent ≠ 0)))),26⟩

omit [DecidableEq V] in
theorem lowSeed_ok (B : Matrix V V K) (r : V → Bool) (F : V → Stamp V)
    (m : V → V) (a : V → List V) (i : V) (s : Seg V) :
    lowSeed B r F m (rows a) i (encode s) =
      observe project (DNS.lowSeed B r F m a i s) := rfl

def lowCompare (B : Matrix V V K) (F : V → Stamp V)
    (a : V → Sized V) (n : ℕ) (i j : V) (s : Tree V) : Service V :=
  if (F j).depth < (F i).depth then
    ⟨(s,some ⟨some j,(a i).data⟩),discardFee⟩
  else if (F i).depth < (F j).depth then
    ⟨(s,some ⟨some i,(a j).data⟩),discardFee⟩
  else
    let y := collect B i j (ratio B F i j) (6*n+1) s
    ⟨(y.result.1,some ⟨some j,y.result.2.data⟩),y.time+equalFee⟩

theorem lowCompare_ok (B : Matrix V V K) (F : V → Stamp V)
    (a : V → List V) (n : ℕ) (i j : V) (s : Seg V) :
    lowCompare B F (rows a) n i j (encode s) =
      observe project (DNS.lowCompare B F a n i j s) := by
  simp only [lowCompare,DNS.lowCompare,collect_ok]
  split
  · rfl
  split <;> rfl

def low (B : Matrix V V K) (r : V → Bool) (F : V → Stamp V)
    (m : V → V) (a : V → Sized V) (n : ℕ) : Rules V :=
  ⟨lowSeed B r F m a,lowCompare B F a n⟩

theorem low_ok (B : Matrix V V K) (r : V → Bool) (F : V → Stamp V)
    (m : V → V) (a : V → List V) (n : ℕ) :
    Match (low B r F m (rows a) n) (lowOps B r F m a n) :=
  ⟨lowSeed_ok B r F m a,lowCompare_ok B F a n⟩

end Sizes
end
end FastLDMI.CounterAudit
