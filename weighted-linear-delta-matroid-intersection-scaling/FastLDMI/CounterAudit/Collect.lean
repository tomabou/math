import FastLDMI.CounterAudit.Join
import FastLDMI.Arms.DNS.Gather

/-! Pass measured segment rows through recursive queries and adjacency construction. -/

namespace FastLDMI.CounterAudit
open Arms Arms.DNS
open Arms.Dag (Measured)
open scoped Matrix

noncomputable section
namespace Sizes
variable {V W U T A B K : Type}

variable [Field K] [DecidableEq K]

def leaf (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (x : V) (on : Bool) : Answer V :=
  let r : Sized V := if 0 < b ∧ on ∧ B i x ≠ c * B j x then ⟨[x],1⟩ else ⟨[],0⟩
  ⟨(.leaf x on,r),23⟩

theorem leaf_ok (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (x : V) (on : Bool) :
    leaf B i j c b x on = observe out (Seg.leafCheck B i j c b x on) := by
  simp only [leaf,Seg.leafCheck]
  split <;> rfl

variable [DecidableEq V]

/-- Known examines only the component names. The unused projection
is filled by an arbitrary empty reference. -/
def test (B : Matrix V V K) (t : Table V) (f : V → Option V) (i j : V) (c : K) :=
  DNS.known B ⟨t.name,fun _ => []⟩ f i j c

theorem test_ok (B : Matrix V V K) (t : Cells V) (f : V → Option V) (i j : V) (c : K) :
    test B (pack t) f i j c = DNS.known B t f i j c := rfl

def collect (B : Matrix V V K) (i j : V) (c : K) : ℕ → Tree V → Answer V
  | b,.leaf x on => leaf B i j c b x on
  | b,.fork m C f L R =>
    if b = 0 then standby (.fork m C f L R) 0 else
    let p := test B C f i j c
    if p.result then standby (.fork m C f L R) p.time else
    let a := collect B i j c b L
    let k := left b a.result.2.size
    let z := collect B i j c k.value R
    finish m C f i j a z p k

theorem collect_ok (B : Matrix V V K) (i j : V) (c : K) (b : ℕ) (s : Seg V) :
    collect B i j c b (encode s) = observe out (s.collect B i j c b) := by
  induction s generalizing b with
  | leaf x on => exact leaf_ok B i j c b x on
  | fork m C f L R lh rh =>
    simp only [encode,collect,Seg.collect,test_ok]
    split
    · rfl
    split
    · rfl
    simp only [lh,rh,(left_ok _ _).1]
    exact finish_ok m C f i j _ _ _ _ _

def atlas (x : Seg V × (V → List V)) := (encode x.1,fun i => view (x.2 i))

def gather (B : Matrix V V K) (a : ℕ) : List V → Tree V → Measured (Tree V × (V → Sized V))
  | [],s => ⟨(s,fun _ => ⟨[],0⟩),4⟩
  | i::l,s =>
    let c := collect B i i 0 (3*a+1) s
    let u := gather B a l c.result.1
    ⟨(u.result.1,Function.update u.result.2 i c.result.2),c.time+u.time+20⟩

theorem gather_ok (B : Matrix V V K) (a : ℕ) (l : List V) (s : Seg V) :
    gather B a l (encode s) = observe atlas (DNS.gather B a l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i l ih =>
    simp only [gather,DNS.gather,collect_ok,observe,out,ih,atlas,contacts]
    rw [store]
    rfl

end Sizes
end
end FastLDMI.CounterAudit
