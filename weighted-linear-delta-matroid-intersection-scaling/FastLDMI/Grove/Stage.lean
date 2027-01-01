import FastLDMI.Isle.Trim
import FastLDMI.Rack.Root

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Grove
open Arbor Polar Motion Isle
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open scoped Classical

/-- A single row stores the new normals for all lengthened nodes. -/
def row (x : Store V K) (d : Decision V K) (i : V) :=
  d.row i - (if x.m i = i then 1 else 0) + Prune.old x i

def leafBasis (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) :=
  cut C (revise (pad C m) x d)

def prolong (R : Matrix V V K) (g : V → K) (u : ℤ) : Twig V K → Twig V K
  | .point => .point
  | .pair _ J => .pair R J
  | .fork l _ b a => .fork (l+u) g b a

def node (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (u : ℤ) (i : V) :=
  match d.mode i with
  | .off => x.nodes i
  | .pin => shorter u (x.nodes i)
  | .full => if Many x d i then .fork u d.row x.toBed x.nodes
      else prolong (leafBasis C m x d) (row x d) u (x.nodes i)

def layer (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (u : ℤ) :
    Store V K :=
  ⟨⟨rename x d,d.next x.m x.q u,d.outer x.B⟩,node C m x d u⟩

def next (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (u : ℤ) :=
  release (layer C m x d u)

def clean (C : Finset V) (m : V → V) (x : Store V K) (d : Decision V K) (u : ℤ) :=
  Prune.trim univ (next C m x d u)

theorem row_eq (v : x.nodes h = .fork l f b a) (r : x.m i = h) (d : Decision V K) :
    row x d i = combine h f d.row i := by
  simp [row,Prune.old,combine,Star.delta,r,v]

theorem patch {T : V → Prop} {w : Twig V K} {R : Matrix V V K}
    (r : Real P T h q L (longer d.row u R h w))
    (t : x.nodes h = w)
    (e : ∀ i, T i → x.m i = h)
    (s : ∀ i, T i → i ∈ C) :
    Real P T h q L (prolong (cut C R) (row x d) u w) := by
  cases w with
  | point => exact r
  | pair M J =>
    cases r with
    | pair y =>
      refine .pair ⟨y.two,y.ne,y.returnTo,y.parity,y.amount,?_,y.unit,y.contact,y.price⟩
      intro i j v w
      exact (y.read i j v w).trans (if_pos ⟨s i v,s j w⟩).symm
  | fork l f b a =>
    cases r with
    | fork y d' =>
      exact .fork (Prune.rewrite_row y (fun i z => row_eq t (e i z) d)) d'


end
end FastLDMI.Grove
