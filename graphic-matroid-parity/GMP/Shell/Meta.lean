import GMP.Shell.CheckCollect
import GMP.Tree.Chart

/-!
# Global record identifiers

Reserve two indices per physical record, including unused records.
The first index names the entire record off center and the high slot
at the center. Only a central record activates its second index. A
source uses the first index alone. The two rows of a central pair have
the same metadata and are distinguished by the parity of their indices.

Kinds 0, 1, 2, 3 and 4 denote unused, direct, source, unit and zero.
The first global index of the zero copy identifies every copy of an
individual shell step in constant time.
-/

namespace GMP.Shell

open GMP.Cost GMP.Reduction.ArrayCode

abbrev Meta := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × Bool

namespace Meta

abbrev kind (r : Meta) := r.1
abbrev level (r : Meta) := r.2.1
abbrev hi (r : Meta) := r.2.2.1
abbrev lo (r : Meta) := r.2.2.2.1
abbrev shell (r : Meta) := r.2.2.2.2.1
abbrev step (r : Meta) := r.2.2.2.2.2.1
abbrev zeroId (r : Meta) := r.2.2.2.2.2.2.1
abbrev entranceHigh (r : Meta) := r.2.2.2.2.2.2.2

def blank : Meta := (0,0,0,0,0,0,0,false)

def readAt (a : Array Meta) (i : ℕ) : Meta := a[i]?.getD blank

def central (h : ℕ) (r : Meta) : Prop := r.kind ≠ 0 ∧ r.level = h

instance (h : ℕ) (r : Meta) : Decidable (central h r) := by
  unfold central
  infer_instance

def firstId (r : ℕ) := 2*r

def secondId (r : ℕ) := 2*r+1

def numRecords (n m : ℕ) := Tree.capacity n m + m

def numRows (n m : ℕ) := 2 * numRecords n m

end Meta

open Meta

def centralTest (h : ℕ) (r : Meta) :=
  branch (Cost.eq r.kind 0) (fun _ => ret false) (fun _ => Cost.eq r.level h)

def atCenter (a : Array Meta) (h i : ℕ) :=
  Cost.bind (Cost.read a i blank) (centralTest h)

def indices (i : ℕ) :=
  Cost.bind (Cost.mul 2 i) fun j =>
  Cost.bind (Cost.add j 1) fun k => ret (j,k)

def metaAt (a : Array Meta) (h i : ℕ) :=
  Cost.bind (Cost.div i 2) fun j =>
  Cost.bind (Cost.read a j blank) fun r =>
  Cost.bind (Cost.mod i 2) fun side =>
  branch (Cost.eq side 0) (fun _ => ret r) (fun _ =>
    branch (centralTest h r) (fun _ => ret r) (fun _ => ret blank))

def decoration (a : Array Meta) (m i : ℕ) :=
  Cost.bind (Cost.div i 2) fun j =>
  Cost.bind (Cost.read a j blank) fun r =>
  Cost.bind (Cost.mod i 2) fun side =>
  branch (Cost.eq side 0)
    (fun _ => branch (Cost.eq r.kind 1) (fun _ => Cost.div j 2) (fun _ => ret m))
    (fun _ => ret m)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

omit [Field F] [DecidableEq F] in
theorem scalarMeta : Scalar F Meta := by certify_cost

theorem exprCenter : Expr F (fun z : ℕ × Meta => centralTest z.1 z.2) := by certify_cost

theorem exprAtCenter :
    ReadFlag F (fun z : Array Meta × ℕ => atCenter z.1 z.2) := by
  dsimp only [ReadFlag]
  certify_cost

theorem exprIndices : Expr F indices := by certify_cost

theorem exprMetaAt :
    Reads F (fun z : Array Meta × ℕ => metaAt z.1 z.2) := by
  dsimp only [Reads]
  certify_cost

theorem exprDecoration :
    Reads F (fun z : Array Meta × ℕ => decoration z.1 z.2) := by
  dsimp only [Reads]
  certify_cost

end Syntax

theorem central_spec (h : ℕ) (r : Meta) :
    (centralTest h r).1 = true ↔ central h r := by
  by_cases e : r.kind = 0 <;> simp [centralTest,Cost.eq,branch,ret,e,central]

theorem central_cost (h : ℕ) (r : Meta) : (centralTest h r).2 ≤ 3 := by
  by_cases e : r.kind = 0 <;> simp [centralTest,Cost.eq,branch,ret,e]

theorem atCenter_spec (a : Array Meta) (h i : ℕ) :
    (atCenter a h i).1 = true ↔ central h (readAt a i) := central_spec _ _

theorem atCenter_cost (a : Array Meta) (h i : ℕ) : (atCenter a h i).2 ≤ 5 := by
  have := central_cost h (readAt a i)
  change 1 + (centralTest h (readAt a i)).2 + 1 ≤ 5
  omega

theorem indices_eq (i : ℕ) : indices i = ((firstId i,secondId i),4) := rfl

def entry (a : Array Meta) (h i : ℕ) : Meta :=
  let r := readAt a (i/2)
  if i%2 = 0 ∨ central h r then r else blank

def label (a : Array Meta) (m i : ℕ) :=
  if i%2 = 0 ∧ (readAt a (i/2)).kind = 1 then (i/2)/2 else m

theorem metaAt_spec (a : Array Meta) (h i : ℕ) :
    (metaAt a h i).1 = entry a h i ∧ (metaAt a h i).2 ≤ 12 := by
  have cost := central_cost h (readAt a (i/2))
  unfold readAt at cost
  by_cases even : i%2 = 0
  · simp [metaAt,Cost.bind,Cost.div,Cost.read,Cost.mod,Cost.eq,branch,ret,entry,readAt,even]
  by_cases live : central h (a[i/2]?.getD blank) <;>
    simp [metaAt,Cost.bind,Cost.div,Cost.read,Cost.mod,Cost.eq,branch,ret,entry,readAt,
      even,central_spec,live] <;> omega

theorem decoration_spec (a : Array Meta) (m i : ℕ) :
    (decoration a m i).1 = label a m i ∧ (decoration a m i).2 ≤ 11 := by
  by_cases even : i%2 = 0 <;> by_cases live : (a[i/2]?.getD blank).kind = 1 <;>
    simp [decoration,Cost.bind,Cost.div,Cost.read,Cost.mod,Cost.eq,branch,ret,label,readAt,
      even,live]

theorem entry_first (a : Array Meta) (h r : ℕ) :
    entry a h (firstId r) = readAt a r := by simp [entry,firstId]

theorem entry_second (a : Array Meta) (h r : ℕ) :
    entry a h (secondId r) = if central h (readAt a r) then readAt a r else blank := by
  simp [entry,secondId,show (2*r+1)/2 = r by omega]

theorem label_first (a : Array Meta) (m r : ℕ) :
    label a m (firstId r) = if (readAt a r).kind = 1 then r/2 else m := by simp [label,firstId]

theorem label_second (a : Array Meta) (m r : ℕ) :
    label a m (secondId r) = m := by simp [label,secondId]

end GMP.Shell
