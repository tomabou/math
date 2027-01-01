import FastLDMI.Blocking.Bulk
import FastLDMI.MM.Principal

/-! Decode the extension list into the actual arrays of marked positions.
One pass per returned extension is sufficient, including zero-width
layers and a zero-length answer. -/

namespace FastLDMI.Blocking.Root
open MM

namespace Shape

def Masks : {n : ℕ} → Shape n → Type
  | _,.base n => Flags n
  | _,.step s n => s.Masks × Flags n

def marked : {n : ℕ} → (s : Shape n) → s.Masks → s.Slice
  | _,.base _,a => Schur.mask a
  | _,.step s _,a => (s.marked a.1,Schur.mask a.2)

end Shape

namespace Marks
open Term

variable {K : Type} [Field K] [DecidableEq K] {n : ℕ} {s : Shape n}

def blank : Term K Unit (Flags n) := tab (nz zero)

def add : Term K (Flags n × Duo n) (Flags n) :=
  tab <| ((snd.left.up.neq snd).both (snd.right.up.neq snd)).select
    (fst.up.get snd) one.nz

theorem blank_val : Schur.mask ((blank (K := K) (n := n)).val ()) = ∅ := by
  ext i
  simp [Schur.mask,blank,tab,nz,zero]

theorem add_val (l : Flags n) (a : Duo n) :
    Schur.mask ((add (K := K)).val (l,a)) = Shape.pairSet a ∪ Schur.mask l := by
  ext i
  simp [Schur.mask,Shape.pairSet,add,tab,nz,one,Term.get,left,right,fst,snd,up,pipe,both,neq,select]
  grind

theorem blank_work : (blank (K := K) (n := n)).work = 4 + n*6 := by
  simp only [blank,work,tab,nz,zero,Atom.work,Code.work,loopCost]
  ring

theorem add_work : (add (K := K) (n := n)).work = 4+n*45 := by
  simp only [add,work,tab,select,neq,both,up,pipe,left,right,Term.get,fst,snd,pair,nz,one,
    Atom.work,Code.work,loopCost]
  ring

def reset (K : Type) [Field K] [DecidableEq K] :
    {n : ℕ} → (s : Shape n) → Result s.Masks
  | _,.base n =>
    let a := (blank (K := K) (n := n)).run ()
    ⟨a.value,1+1+a.cost⟩
  | _,.step s n =>
    let x := reset K s
    let y := (blank (K := K) (n := n)).run ()
    ⟨(x.value,y.value),1+1+x.cost+1+y.cost+2⟩

def enter (K : Type) [Field K] [DecidableEq K] :
    {n : ℕ} → (s : Shape n) → s.Masks → Move s → Result s.Masks
  | _,.base n,t,z =>
    let a := (add (K := K) (n := n)).run (t,z.1)
    ⟨a.value,1+1+2+a.cost⟩
  | _,.step s n,t,z =>
    let x := enter K s t.1 (z.2.2,z.2.1)
    let y := (add (K := K) (n := n)).run (t.2,z.1)
    ⟨(x.value,y.value),1+4+2+x.cost+2+2+y.cost+2⟩

def collect (K : Type) [Field K] [DecidableEq K] (s : Shape n) :
    List (Move s) → Result s.Masks
  | [] =>
    let z := reset K s
    ⟨z.value,1+z.cost⟩
  | a::L =>
    let y := collect K s L
    let z := enter K s y.value a
    ⟨z.value,1+1+1+y.cost+1+z.cost⟩

end Marks
end FastLDMI.Blocking.Root
