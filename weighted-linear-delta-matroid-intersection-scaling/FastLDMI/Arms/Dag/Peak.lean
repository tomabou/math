import FastLDMI.Arms.Dag.Series
import FastLDMI.Arms.Selection

/-! # An index scan, charging every membership test and comparison

The order keys are scalar indices supplied with the dense table.
Only the order of the keys is used.
-/
open Finset LDMI
namespace FastLDMI.Arms.Dag
open Micro

structure Order (I : Type) [LinearOrder I] where
  axis : Axis I
  key : I → ℕ
  increasing : StrictMono key

namespace Order

variable {I K : Type} [LinearOrder I] [Field K] [DecidableEq K]

abbrev Search (I : Type) := (I → ℕ) × Finset I

def pick (p : Search I) (i : I) (a : Option I) :=
  if i ∈ p.2 then
    match a with
    | none => some i
    | some j => if p.1 j < p.1 i then some i else a
  else a

def peak (d : Order I) (s : Finset I) : Option I :=
  d.axis.indices.foldl (fun a i => pick (d.key,s) i a) none

def chooseCode (K : Type) [Field K] [DecidableEq K] (d : Axis I) :
    Code K 180 (fun x : (Search I × I) × Option I => pick x.1.1 x.1.2 x.2) := by
  let q := Code.input K ((Search I × I) × Option I)
  let v := q.first.last
  let u := q.last
  let r := q.fst I
  let a := r.first.first.first
  let test := (a.atIdx d (Code.right K _ I)).binary (a.atIdx d r.first.last) .less
  refine Code.asFunction (Code.cap (Code.branch (q.first.first.last.mem d v)
    (Code.option u (v.use .yes) (Code.branch test ((v.fst I).use .yes) r.last))
    u) ?_) ?_
  · simp only [Atom.time];omega
  rintro ⟨⟨⟨g,s⟩,i⟩,x⟩
  cases x <;> simp [pick]

def peakCode (K : Type) [Field K] [DecidableEq K] (d : Axis I) :
    Code K (5+d.len*184)
      (fun x : Search I => d.indices.foldl (fun y i => pick x i y) none) :=
  Code.fold d (.atom .no) (chooseCode K d)

def Maximal (s : Finset I) (x : Option I) :=
  match x with
  | none => s = ∅
  | some i => i ∈ s ∧ ∀ j ∈ s, j ≤ i

theorem peak_max (d : Order I) (s : Finset I) : Maximal s (d.peak s) := by
  have f (v : List I) (r : Finset I) (x : Option I) (u : Maximal r x) :
      Maximal (r ∪ (v.toFinset ∩ s))
        (v.foldl (fun y i => pick (d.key,s) i y) x) := by
    induction v generalizing r x with
    | nil => simpa using u
    | cons i v ih =>
      rw [List.foldl_cons]
      by_cases m : i ∈ s
      · have h : r ∪ ((i :: v).toFinset ∩ s) = insert i r ∪ (v.toFinset ∩ s) := by
          ext j; simp;grind
        rw [h]
        apply ih
        simp only [pick,m,if_true]
        cases x with
        | none =>
          change r = ∅ at u
          subst r;simp [Maximal]
        | some j =>
          obtain ⟨a,b⟩ := u
          change Maximal (insert i r) (if d.key j < d.key i then some i else some j)
          split
          · next e =>
            have k : j < i := d.increasing.lt_iff_lt.mp e
            refine ⟨mem_insert_self _ _,fun t n => ?_⟩
            exact (mem_insert.mp n).elim le_of_eq (fun y => (b _ y).trans k.le)
          next e =>
            have k : i ≤ j := le_of_not_gt (fun n => e (d.increasing n))
            refine ⟨mem_insert_of_mem a,fun t n => ?_⟩
            exact (mem_insert.mp n).elim (fun p => p.symm ▸ k) (b _)
      have h : r ∪ ((i :: v).toFinset ∩ s) = r ∪ (v.toFinset ∩ s) := by
        ext j;simp;grind
      rw [h]
      apply ih
      simpa only [pick,m,if_false] using u
  have h : d.axis.indices.toFinset ∩ s = s :=
    inter_eq_right.mpr (fun i _ => List.mem_toFinset.mpr (d.axis.contains i))
  simpa [h,peak] using f d.axis.indices ∅ none rfl

end Order
end FastLDMI.Arms.Dag
