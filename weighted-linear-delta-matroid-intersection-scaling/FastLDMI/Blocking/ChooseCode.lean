import FastLDMI.Blocking.Search
import FastLDMI.Blocking.Colour

/-! Scalar code for the three predicates of §8.1 and for colour merging. -/

namespace FastLDMI.Blocking.Root
open MM

abbrev Flags (m : ℕ) := Fin m → Bool
abbrev Colours (m : ℕ) := Fin m → Fin m
abbrev Probe (K : Type) (m : ℕ) := Flags m × Colours m × (Fin m → K × K)

namespace Probe
open Term

variable {K A : Type} [Field K] [DecidableEq K] {m n k : ℕ}

def build : Term K (Buffer K m n k × Fin n × Fin n) (Fin m → K × K) :=
  tab <| pair (Buffer.read fst.up snd snd.left.up) (Buffer.read fst.up snd snd.right.up)

def nz (x : Term K A (K × K)) := x.left.nz.either x.right.nz

def det (x y : Term K A (K × K)) := Buffer.determinant x.left x.right y.left y.right

def firstTest : Term K (Probe K m × Fin m) Bool :=
  (fst.left.get snd).both (nz (fst.right.right.get snd))

def secondTest : Term K ((Probe K m × Fin m) × Fin m) Bool :=
  ((fst.left.pair snd).pipe firstTest).both <|
    (fst.left.right.left.get snd).neq (fst.left.right.left.get fst.right)

def thirdTest : Term K ((Probe K m × Fin m) × Fin m) Bool :=
  (fst.left.left.get snd).both <|
    (det (fst.left.right.right.get fst.right) (fst.left.right.right.get snd)).nz

def decidePair : Term K (Probe K m × Fin m × Fin m × Fin m) (Fin m × Fin m) :=
  let w : Term K (Probe K m × Fin m × Fin m × Fin m) (Fin m → K × K) := fst.right.right
  let c : Term K (Probe K m × Fin m × Fin m × Fin m) (Colours m) := fst.right.left
  let a : Term K (Probe K m × Fin m × Fin m × Fin m) (Fin m) := snd.left
  let b : Term K (Probe K m × Fin m × Fin m × Fin m) (Fin m) := snd.right.left
  let g : Term K (Probe K m × Fin m × Fin m × Fin m) (Fin m) := snd.right.right
  (det (w.get a) (w.get b)).nz.select (a.pair b) <|
    ((c.get a).neq (c.get g)).select (a.pair g) (b.pair g)

def joinCode : Term K (Colours m × Fin m × Fin m) (Colours m) :=
  tab <| ((fst.up.get snd).neq (fst.up.get snd.right.up)).select
    (fst.up.get snd) (fst.up.get snd.left.up)

theorem build_val (b : Buffer K m n k) (p q : Fin n) :
    build.val (b,p,q) = pairAt (Buffer.value b) p q := by
  simp only [build,tab,pair,Buffer.read_val]
  rfl

theorem firstTest_val (z : Probe K m) (i : Fin m) :
    firstTest.val (z,i) = decide (present z.1 z.2.2 i) := by
  simp [firstTest,both,nz,Term.nz,either,Term.get,fst,snd,left,right,pipe,present,
    Prod.ext_iff]

theorem secondTest_val (z : Probe K m) (a i : Fin m) :
    secondTest.val ((z,a),i) = decide (other z.1 z.2.1 z.2.2 a i) := by
  simp only [secondTest,both,pipe,pair,firstTest_val]
  simp [Term.get,fst,snd,left,right,pipe,neq,other]

theorem thirdTest_val (z : Probe K m) (a i : Fin m) :
    thirdTest.val ((z,a),i) = decide (fresh z.1 z.2.2 a i) := by
  simp [thirdTest,both,det,Buffer.determinant,mul,sub,Term.nz,Term.get,fst,snd,left,right,
    pipe,fresh,cross]

theorem decidePair_val (z : Probe K m) (a b g : Fin m) :
    decidePair.val (z,a,b,g) = winner z.2.1 z.2.2 a b g := by
  simp [decidePair,select,pair,det,Buffer.determinant,mul,sub,Term.nz,Term.get,fst,snd,left,right,
    pipe,neq,winner,cross]

theorem joinCode_val (c : Colours m) (a b : Fin m) :
    (joinCode (K := K)).val (c,a,b) = merge c a b := by
  funext i
  simp [joinCode,tab,up,pipe,fst,snd,left,right,Term.get,neq,select,merge]

end Probe
end FastLDMI.Blocking.Root
