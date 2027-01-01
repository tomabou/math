import FastLDMI.CounterAudit.Wave
import FastLDMI.Arms.DNS.Threshold

/-! Prepare all counters once and use the same length in both searches and the wave loop. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

def anyHigh (a : V → Sized V) (n : ℕ) : List V → Measured Bool
  | [] => ⟨false,3⟩
  | i::l =>
    let u := anyHigh a n l
    ⟨decide (3*n < (a i).size) || u.result,u.time+14⟩

theorem anyHigh_ok (a : V → List V) (n : ℕ) (l : List V) :
    anyHigh (rows a) n l = DNS.anyHigh a n l := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [anyHigh,ih]; rfl

variable [DecidableEq V]

def isRoot (a : V → Sized V) (n : ℕ) (v : V) (e : Bool) (i : V) : Measured Bool :=
  ⟨decide (3*n < (a i).size) || ((!e) && decide (i = v)),17⟩

def sources (a : V → Sized V) (n : ℕ) (v : V) (l : List V) : Measured (V → Bool) :=
  let m := anyHigh a n l
  let t := scatter (fun _ => false) (isRoot a n v m.result) l
  ⟨t.result,m.time+t.time+7⟩

theorem sources_ok (a : V → List V) (n : ℕ) (v : V) (l : List V) :
    sources (rows a) n v l = DNS.sources a n v l := by
  rw [sources,anyHigh_ok]
  rfl

variable [Field K] [DecidableEq K]

/-- The adjacency pass counts the visited vertices. The increment and
two scalar moves occupy four of its twenty body ticks. -/
def scan (B : Matrix V V K) (a : ℕ) :
    List V → Tree V → Measured ((Tree V × (V → Sized V)) × ℕ)
  | [],s => ⟨((s,fun _ => ⟨[],0⟩),0),4⟩
  | i::l,s =>
    let c := collect B i i 0 (3*a+1) s
    let u := scan B a l c.result.1
    let z := successor u.result.2
    ⟨((u.result.1.1,Function.update u.result.1.2 i c.result.2),z.value),
      c.time+u.time+(16+z.events.length)⟩

theorem scan_count (B : Matrix V V K) (a : ℕ) (l : List V) (s : Tree V) :
    scan B a l s = observe (fun p => (p,l.length)) (gather B a l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    rw [scan,ih]
    rfl

theorem scan_ok (B : Matrix V V K) (a : ℕ) (l : List V) (s : Seg V) :
    scan B a l (encode s) = observe (fun p => ((encode p.1,rows p.2),l.length))
      (DNS.gather B a l s) := by
  rw [scan_count,gather_ok]
  rfl

def threshold (B : Matrix V V K) (m : V → V) (v : V) (a : ℕ)
    (l : List V) (s : Tree V) : Response V :=
  let z := scan B a l s
  let adj := z.result.1.2
  let xs := (⟨l,z.result.2⟩ : Sized V)
  let p := attempt (high B m adj a) (ceiling a) xs z.result.1.1
  let r := sources adj a v l
  let f := breadth r.result (row m (ptr adj)) a xs
  let q := attempt (low B r.result f.result m adj a) (ceiling a) xs p.result.1
  ⟨(q.result.1,priority p.result.2 q.result.2),z.time+p.time+r.time+f.time+q.time+trialFee⟩

theorem threshold_ok (B : Matrix V V K) (m : V → V) (v : V) (a : ℕ)
    (l : List V) (s : Seg V) :
    threshold B m v a l (encode s) = observe project (DNS.threshold B m v a l s) := by
  simp only [threshold,scan_ok,observe,sources_ok]
  have eq : (⟨l,l.length⟩ : Sized V) = view l := rfl
  simp only [eq,breadth_ok,attempt_ok (high_ok _ _ _ _),observe,project,
    attempt_ok (low_ok _ _ _ _ _ _)]
  rfl

end Sizes
end
end FastLDMI.CounterAudit
