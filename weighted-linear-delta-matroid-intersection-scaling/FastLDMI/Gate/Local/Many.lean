import FastLDMI.Gate.Local.Exact
import FastLDMI.Audit.Calls.Dune
import FastLDMI.Arms.TJ.Multiple

/-! # Termination domain of the installed multiple-start procedure

The zero-mask condition on the normal of the parent is not used. The
empty list of starts does not need a well-formed input for the final
multiple-start call.
-/
open Matrix Finset LDMI
namespace FastLDMI.Gate.Local
open Polar Arms TJ Audit.Calls Port Gale Coast Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {h q m : V → V} {B : Matrix V V K} {A : Site V K} {H D s : Finset V}
    {k : ℕ} {p : V} {l r : List V} {C : V → V → K}

theorem many (d : Axis V)
    (u : l ≠ [] → Many.Input q B s D m l C ∧ s.card ≤ 2^k) :
    ∃ o n, Many.Extended.machine d k (q,B,s,D,m,l,C) o n := by
  cases l with
  | nil => exact ⟨_,_,BuildMany.Solve.nil⟩
  | cons j l =>
    obtain ⟨g,b⟩ := u (List.cons_ne_nil _ _)
    obtain ⟨o,n,w,_⟩ := BuildMany.done d g b
    exact ⟨o,n,w⟩

theorem begin (d : Axis V) (w : Fielding h q B H p l r)
    (c : Calm h B A.zone) (a : Bright h B A) (i : p ∈ A.zone)
    (u : Pins h B A.zone H D m) (b : r.length ≤ 2^k) :
    ∃ o n, Dune.Begin d k (Many.Extended.machine d k) (l,r,h,q,B,A,p,H,D,m) o n := by
  obtain ⟨P,t,n,e,y,g,_⟩ := Dune.ramp d k w c a i b
  obtain ⟨N,j,f,⟨_,g',_⟩,_⟩ := Dune.grow d k g y u b
  have h₁ := (Nat.le_of_add_left_le (Dune.width g)).trans b
  obtain ⟨z,m',x⟩ := many (k:=k) d (fun _ => ⟨g'.many u,h₁⟩)
  exact ⟨_,_,.run (.run e f) x⟩

theorem dune_plant (d : Axis V) (w : Fielding h q B H p l r)
    (c : Calm h B A.zone) (a : Bright h B A) (i : p ∈ A.zone)
    (u : Pins h B A.zone H D m) (b : r.length ≤ 2^k) :
    Linked (Dune.Begin d k (Many.Extended.machine d k)) (l,r,h,q,B,A,p,H,D,m) 0 pass
      (Dune.plant d k (Many.Extended.machine d k) (Many.Extended.serves d k).det
        (l,r,h,q,B,A,p,H,D,m)) :=
  Linked.direct (p:=Dune.Begin d k (Many.Extended.machine d k)) (x:=(l,r,h,q,B,A,p,H,D,m))
    (Dune.det (w:=Many.Extended.machine d k) d k (Many.Extended.serves d k).det)
    ([],∅,Dune.empty V K) (begin d w c a i u b)

end
end FastLDMI.Gate.Local
