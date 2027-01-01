import FastLDMI.Arms.DNS.Prepare
import FastLDMI.Arms.DNS.Sample
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.DNS
open Polar Dag Scalar

variable {V K : Type} [DecidableEq V] [Field K]
    {d : Axis V} {h : V → V} {B : Matrix V V K} {s t u q : Finset V}
    {i j r x y z : V} {n m a k : ℕ}

/-! # The segment comparison query

For a given scalar `c`, return up to `b` distinct active mismatch columns
of row `i` versus `c` times row `j`. Incomplete searches retain every
class discovery made in a fully traversed child.
-/

namespace Seg
variable {C : Cells V} {f : V → Option V} {L R T : Seg V}
    {l u' v' : List V} [DecidableEq K]
variable {c : K} {b : ℕ}


abbrev Reply (V : Type) := Measured (Seg V × List V)

structure Answer (B : Matrix V V K) (s : Finset V) (n k : ℕ)
    (T : Seg V) (i j : V) (c : K) (b : ℕ) (r : Reply V) : Prop where
  ready : Ready B s n r.result.1
  cover : r.result.1.cover = T.cover
  live : r.result.1.live = T.live
  sample : Sample (diff B T.live i j c) b r.result.2
  time : r.time+r.result.1.pot s k ≤ T.pot s k+100+500*n*r.result.2.length

def standby (T : Seg V) (t : ℕ) : Reply V :=
  ⟨(T,[]),t+steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.write,.write,.write]⟩

def record (C : Cells V) (i j : V) (m : ℕ) : Measured (Cells V) :=
  if m = 0 then
    let z := C.fuse i j
    ⟨z.result,z.time+steps [.read,.jump,.read,.jump,.write]⟩
  else
    ⟨C,steps [.read,.jump,.read,.write]⟩

def overhead := steps [.read,.jump,.read,.jump,.read,.read,.read,.read,.jump,.read,.jump,
  .read,.read,.read,.read,.read,.jump,.read,.read,.read,.read,.add,.read,.read,.read,
  .read,.read,.jump,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,
  .read,.read,.write,.write,.write,.write,.write,.write,.write,.write,.write]

def finish (m : ℕ) (C : Cells V) (f : V → Option V) (i j : V)
    (a z : Reply V) (t : ℕ) : Reply V :=
  let l := paste z.result.2 a.result.2
  let w := record C i j l.result.length
  ⟨(.fork m w.result f a.result.1 z.result.1,l.result),
    t+a.time+z.time+l.time+w.time+overhead⟩

def leafCheck (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (x : V) (on : Bool) : Reply V :=
  ⟨(.leaf x on,if 0 < b ∧ on ∧ B i x ≠ c * B j x then [x] else []),
    steps [.read,.jump,.read,.jump,.read,.jump,.read,.read,.read,.read,.read,.read,.read,
      .mul,.add,.jump,.read,.jump,.write,.write,.write,.write,.write]⟩

def collect (B : Matrix V V K) (i j : V) (c : K) : ℕ → Seg V → Reply V
  | b,.leaf x on => leafCheck B i j c b x on
  | b,.fork m C f L R =>
    if b = 0 then standby (.fork m C f L R) 0 else
    let p := known B C f i j c
    if p.result then standby (.fork m C f L R) p.time else
    let a := collect B i j c b L
    let z := collect B i j c (b-a.result.2.length) R
    finish m C f i j a z p.time

theorem standby_ok (k : ℕ) (p : Ready B s n T)
    (a : Sample (diff B T.live i j c) b []) {t : ℕ} (q : t ≤ 22) :
    Answer B s n k T i j c b (T.standby t) := by
  refine ⟨p,rfl,rfl,a,?_⟩
  simp only [standby,steps,List.length_cons,List.length_nil,mul_zero]
  omega

theorem leafCheck_ok (s : Finset V) (n k : ℕ) (B : Matrix V V K) (i j : V)
    (c : K) (b : ℕ) (x : V) (on : Bool) :
    Answer B s n k (.leaf x on) i j c b (leafCheck B i j c b x on) := by
  refine ⟨.leaf _ _ _,rfl,rfl,?_,?_⟩
  · by_cases h : 0 < b
    · cases on with
      | false =>
        simp only [leafCheck,live,Bool.false_eq_true,if_false,and_false,false_and,diff,filter_empty]
        exact Sample.nil _
      | true =>
        by_cases e : B i x = c * B j x
        · simpa [leafCheck,h,e,live,diff,Finset.filter_singleton] using (Sample.nil (V := V) b)
        simpa [leafCheck,h,e,live,diff,Finset.filter_singleton] using Sample.singleton x h
    have e : b = 0 := by omega
    subst b
    simpa [leafCheck] using Sample.zero (diff B (leaf x on).live i j c)
  simp only [leafCheck,steps,List.length_cons,List.length_nil,pot]
  omega

end Seg

end FastLDMI.Arms.DNS
