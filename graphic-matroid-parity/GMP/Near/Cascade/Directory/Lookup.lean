import GMP.Near.Cascade.Directory.Setup

/-!
# Constant work after a predecessor count is known

A catalog record simultaneously reports the local anchor and the
two adjacent child counts after one comparison in each child list.
-/

namespace GMP.Near.Cascade.Directory

open GMP.Cluster GMP.Near.Sample GMP.Near.Virtual GMP.Near.Route GMP.Near.Fixed

def Found (w : State) (r q p : ℕ) :=
  Prefix (Merge.keysAt w.1 (span w.2 r)) (span w.2 r).2 q p

def pointers (w : State) (r p : ℕ) :=
  (Merge.rows w.1 (span w.2 r).1 p).2

def jump (w : State) (r j q p : ℕ) (right : Bool) :=
  let ptr := pointers w r p
  let t := if right then ptr.2.2 else ptr.2.1
  let s := span w.2 j
  Merge.correction (Merge.keysAt w.1 s) s.2 q t

def answer (z : Context) (w : State) (r p : ℕ) :=
  Cascade.report z.y z.e r (pointers w r p).1

def next (u : State × ℕ × ℕ × ℕ × ℕ × Bool) :=
  jump u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2.1 u.2.2.2.2.2

def value (u : Context × State × ℕ × ℕ) :=
  answer u.1 u.2.1 u.2.2.1 u.2.2.2

def read (u : (State × ℕ) × ℕ) := Merge.keysAt u.1.1.1 (span u.1.1.2 u.1.2) u.2

section Syntax
variable {F : Type} [Field F] [DecidableEq F]

def nextFormula : Formula F next := by fixed_formula

def valueFormula : Formula F value := by fixed_formula

def readFormula : Formula F read := by fixed_formula

end Syntax

variable {z : Context} {R K r q p : ℕ} {d : Bool} {w : State}

theorem Found.counts (f : Found w r q p) (h : Complete z K w r) :
    Merge.Counts (Merge.streams (plan z w.2 r) w.1) (Merge.sizes (plan z w.2 r)) q
      (pointers w r p) := by
  have seq := h.1.2.2.2
  have cut : Prefix (Merge.keys (Merge.rows w.1 (span w.2 r).1)) (span w.2 r).2 q p := f
  rw [h.1.2.1] at seq cut
  exact seq.transfer cut

theorem Found.local (f : Found w r q p) (a : Ready z R K) (b : Progress z K z.L w)
    (alive : live z r) (hq : Valid K q) :
    Anchor z.y.s z.y.a r q (answer z w r p) := by
  have h := b.complete _ (a.finish.mpr alive)
  exact a.second.report alive.bound (f.counts h).1 hq

theorem Found.descend (f : Found w r q p) (a : Ready z R K) (b : Progress z K z.L w)
    (alive : live z r) (below : live z (child z r d)) :
    Found w (child z r d) q (jump w r (child z r d) q p d) := by
  have h := b.complete _ (a.finish.mpr alive)
  have g := (b.complete _ (a.finish.mpr below)).1.sorted
  cases d
  · exact Merge.even_cut g (f.counts h).2.1
  exact Merge.even_cut g (f.counts h).2.2

theorem Complete.length (a : Complete z K w r) :
    (span w.2 r).2 ≤ (2*K+2)*(z.x.H+1) :=
  a.2.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

end GMP.Near.Cascade.Directory
