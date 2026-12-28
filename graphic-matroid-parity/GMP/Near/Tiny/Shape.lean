import GMP.Near.Short.Index

/-!
# Mixed radix for the universal short-list lookup

A shape consists of a physical list bound and a cut slot bound.
The address is a tuple of ordinary short integers. The bound on
its *bit length* is proved separately and used at regime selection.
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

abbrev Shape := ℕ × ℕ
abbrev Header := Shape × ℕ × ℕ × ℕ × ℕ

def radix (d : Shape) := d.1+d.2+2
def unitSize (d : Shape) := d.2+1
def cells (d : Shape) := unitSize d ^ 4
def rows (d : Shape) := radix d ^ (d.1*5)
def bounds (d : Shape) := radix d ^ (d.2*4)
def tests (d : Shape) := radix d ^ 32
def bitmap (d : Shape) := 2 ^ cells d

theorem pos (d : Shape) : 0 < radix d := Nat.succ_pos _

def header (d : Shape) : Header := (d,rows d,bounds d,tests d,bitmap d)

theorem rowPoly : Poly radix Prod.fst :=
  (Poly.param radix).mono fun d => by unfold radix; omega

theorem cutPoly : Poly radix Prod.snd :=
  (Poly.param radix).mono fun d => by unfold radix; omega

theorem cellPoly : Poly radix cells := (cutPoly.plus 1).power 4

def headerCode : Code radix header := by
  let p : Code radix radix := Code.fixed _ (by fixed_formula)
  let a : Code radix (fun d => d.1*5) := Code.fixed _ (by fixed_formula)
  let b : Code radix (fun d => d.2*4) := Code.fixed _ (by fixed_formula)
  let u : Code radix unitSize := Code.fixed _ (by fixed_formula)
  let c := u.pow (Code.number _ 4) (Poly.const _ _)
  let idd : Code radix id := Code.fixed _ (by fixed_formula)
  exact idd.both ((p.pow a (rowPoly.times 5)).both ((p.pow b (cutPoly.times 4)).both
    ((p.pow (Code.number _ 32) (Poly.const _ _)).both ((Code.number _ 2).pow c cellPoly))))

def capacity (h : Header) :=
  h.2.1 * h.2.2.1 * h.2.2.2.1 * h.2.2.2.2 * h.2.2.2.2 * radix h.1

def amount : Code (fun h => radix h.1) capacity := Code.fixed _ (by fixed_formula)

abbrev Packet := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

def address (h : Header) (q : Packet) :=
  ((((q.1*h.2.2.1+q.2.1)*h.2.2.2.1+q.2.2.1)*h.2.2.2.2+q.2.2.2.1)*h.2.2.2.2+
    q.2.2.2.2.1)*radix h.1+q.2.2.2.2.2

def decode (h : Header) (a : ℕ) : Packet :=
  let r := a/radix h.1
  let s := r/h.2.2.2.2
  let t := s/h.2.2.2.2
  let u := t/h.2.2.2.1
  (u/h.2.2.1,u%h.2.2.1,t%h.2.2.2.1,s%h.2.2.2.2,r%h.2.2.2.2,a%radix h.1)

structure Fits (d : Shape) (q : Packet) : Prop where
  state : q.1 < rows d
  cuts : q.2.1 < bounds d
  raw : q.2.2.1 < tests d
  falseMask : q.2.2.2.1 < bitmap d
  trueMask : q.2.2.2.2.1 < bitmap d
  exclusion : q.2.2.2.2.2 < radix d

theorem Fits.encode {d : Shape} {q : Packet} (h : Fits d q) :
    address (header d) q < capacity (header d) ∧
      decode (header d) (address (header d) q) = q := by
  open Micro.Guide in
    refine ⟨code_lt h.exclusion (code_lt h.trueMask (code_lt h.falseMask
      (code_lt h.raw (code_lt h.cuts h.state)))),?_⟩
  open Micro.Guide in
    simp only [decode,address,header,code_div _ h.exclusion,code_div _ h.trueMask,
      code_div _ h.falseMask,code_div _ h.raw,code_div _ h.cuts,code_mod _ h.exclusion,
      code_mod _ h.trueMask,code_mod _ h.falseMask,code_mod _ h.raw,code_mod _ h.cuts]

end GMP.Near.Tiny
