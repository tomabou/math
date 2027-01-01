import FastLDMI.Gate.Local.Exact
import FastLDMI.Audit.Calls.Brook
import FastLDMI.Arms.TJ.Single

/-! # Termination domain of the installed single-site procedure

The small branch just executes the base program. On the large branch
the parent site need not have a unique distinguished coordinate.
-/
open Matrix Finset LDMI
namespace FastLDMI.Gate.Local
open Polar Arms TJ TJ.Loom Audit.Calls
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    {h m : V → V} {B : Matrix V V K} {A : Site V K} {D : Finset V}
    {k c : ℕ} {N : List (Block V K)} {Q : List (Site V K)}

theorem weave (d : Axis V) (t : 2 < A.zone.card) (a : A.Active h B)
    (x : Sparse h B A.zone D m) (e : blank (erased D m A.zone) A.normal)
    (z : Prepared h B A.zone D m c N Q) (q : Slice h B A.zone Q) :
    ∃ o n, Weave d B A D m N o n := by
  have y := z.width_eq q.march
  obtain ⟨P,v,w,rfl,b⟩ := Links.prepare z (n:=A.zone.card) (l:=0) (by rw [zero_add,y])
  have g := b.grid q.march x q.clean.alt e
  have r := (g.base b.ready q a t).1
  obtain ⟨J,u,n,l⟩ := Shield.print_exists r (TF.standardOrder _)
    (TF.setup A.zone.card B A (flat N)).result.2 (openSet d A.zone D m N A.zone.card).result
  exact ⟨_,_,.run y.symm l⟩

/-- Only a split of a large site needs structural hypotheses. -/
def Branch (h : V → V) (B : Matrix V V K) (A : Site V K) (D : Finset V)
    (m : V → V) (k : ℕ) : Prop :=
  2 < A.zone.card → Clean h B A.zone ∧ A.Active h B ∧ Sparse h B A.zone D m ∧
    blank (erased D m A.zone) A.normal ∧ A.zone.card ≤ 2^k

theorem single (d : Axis V) (u : Branch h B A D m k) :
    ∃ o t, Extended.machine d k (h,B,A,D,m) o t := by
  by_cases y : A.zone.card ≤ 2
  · exact ⟨_,_,Tree.Plant.base y⟩
  have t := lt_of_not_ge y
  obtain ⟨g,a,x,e,b⟩ := u t
  obtain ⟨P,n,r,z,j,_⟩ := Seed.split d g x b
  have jobs (X) (i : X ∈ P) : Tree.job d h B k D m k X :=
    Tree.done d (j _ i).input ((card_le_card (z.march.member i).2.1).trans b) le_rfl
  obtain ⟨N,w,p,f,_⟩ := Tree.woods z.march Subset.rfl j jobs
  obtain ⟨o,s,v⟩ := weave d t a x e f (Tree.turn z j)
  exact ⟨_,_,Tree.Plant.branch t r p v⟩

theorem brook_compute (U : Type) (d : Axis V) (u : Branch h B A D m k) :
    Linked (Extended.machine d k) (h,B,A,D,m) 22 (follow (Audit.Calls.finish U d D m A))
      (Brook.compute U d (Extended.machine d k) (Extended.serves d k).det h B A D m) := by
  refine Linked.through (p:=Extended.machine d k) (x:=(h,B,A,D,m))
    (Extended.serves d k).det (Brook.empty A.pivot K) (single d u)
    (Audit.Calls.finish U d D m A) rfl ?_
  simp only [Brook.compute,Audit.Calls.finish,Pulse.bind_time,Pulse.ref_time,Pulse.join,
    Pulse.ref_val]
  omega

end
end FastLDMI.Gate.Local
