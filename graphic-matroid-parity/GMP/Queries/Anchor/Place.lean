import GMP.Queries.Anchor.Digit

/-!
# Visiting a fixed tuple of coordinates

Compute a vertex address by scalar digit lookups and ordinary
row-major indexing. No operation compares two coordinate tuples.
-/

namespace GMP.Queries.Anchor

open GMP.Cost Keys
open Ordered (Valid bits)

abbrev Walker (X : Type) := Directory × Argument × ℕ × X → Run (Directory × ℕ)

def one : Walker ℕ :=
  fun z =>
  Cost.bind (Cost.mul z.2.2.1 z.2.1.2.2.2) fun a =>
  Cost.bind (frame readDigit (a,z.1,z.2.1,z.2.2.2)) fun r =>
  Cost.bind (Cost.add r.1 r.2.2) fun b =>
  ret (r.2.1,b)

def pair {X : Type} (f : Walker X) : Walker (X × X) :=
  fun z =>
  Cost.bind (frame f ((z.2.1,z.2.2.2.2),z.1,z.2.1,z.2.2.1,z.2.2.2.1)) fun a =>
  f (a.2.1,a.1.1,a.2.2,a.1.2)

def place : (d : ℕ) → Walker (Tuple d)
  | 0 => one
  | d+1 => pair (place d)

def walkCost (c : ℕ) : ℕ → ℕ
  | 0 => c+5
  | d+1 => walkCost c d + walkCost c d + 1

theorem one_checked : Checked Bit one := by certify_cost [readDigit_checked]

theorem pair_checked {X : Type} {f : Walker X} (h : Checked Bit f) : Checked Bit (pair f) := by
  certify_cost

theorem place_checked (d : ℕ) : Checked Bit (place d) := by
  induction d with
  | zero => exact one_checked
  | succ _ ih => exact pair_checked ih

theorem place_spec {p : Directory} (a : Valid p.1) (b : Valid p.2) (L H c R k d : ℕ)
    (x : Tuple d) :
    let s := place d (p,(L,H,c,R),k,x)
    s.1 = (p,offset R (digit p L H c) d k x) ∧
    s.2 ≤ walkCost (digitCost (bits p.1) (bits p.2)) d := by
  induction d generalizing k with
  | zero =>
    obtain ⟨out,tm⟩ := readDigit_spec a b L H c R x
    change ℕ at x
    simp only [place,one,Cost.bind,Cost.mul,Cost.add,ret,frame,out,offset,walkCost]
    exact ⟨True.intro,by omega⟩
  | succ d ih =>
    obtain ⟨e,tm⟩ := ih k x.1
    obtain ⟨f,tv⟩ := ih (offset R (digit p L H c) d k x.1) x.2
    simp only [place,pair,Cost.bind,frame,e,f,offset,walkCost]
    exact ⟨True.intro,by omega⟩

end GMP.Queries.Anchor
