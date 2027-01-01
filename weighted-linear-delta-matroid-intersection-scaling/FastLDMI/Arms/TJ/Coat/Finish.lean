import FastLDMI.Arms.TJ.Coat.Pivot

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Coat

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {G : TF.Book V K n} {u : ℕ → Bool} {Y : Shield.Pins V}
open Shield

variable [DecidableEq K]

/-- Register a projection mask, an exposure table and a chosen pivot.
The two row maps are installed once and executed on each evaluation. -/
def finish (d : Axis V) (D : Finset V) (m : V → V) (A : Site V K) (E : TF.Engine V K)
    (u : ℕ → Bool) : Measured (Extended.Reply V K) :=
  let y := shaded d A D m E u
  let z := pins d D m A y
  let w := choose D A (Coordinates.order d A.zone)
  ⟨⟨⟨pinned d A z.result y,w.result,z.result.label⟩,u⟩,
    z.time+w.time+steps [
    .read,.read,.read,.write,.write,.write,.read,.write,.write,.write,
    .read,.jump,.read,.read,.write,.write,.read,.jump,.write,.write,
    .read,.write,.write,.write,.read,.write,.write,.write,.read,.read,
    .write,.write]⟩

structure Ready (d : Axis V) (h : V → V) (B : Matrix V V K) (A : Site V K)
    (D : Finset V) (m : V → V) (o : Extended.Reply V K) (c : ℕ) : Prop where
  choose : o.pivot = pivot d D A
  unique : TF.Unique o.api
  rule : ∃ n, ∃ F : TF.Book V K n, Extended.Rule h B A D m F o ∧
    TF.Good o.api (project (erased D m A.zone) F) c

theorem Ready.increase {o : Extended.Reply V K} (v : Ready d h B A D m o c)
    (q : c ≤ k) : Ready d h B A D m o k := by
  obtain ⟨n,F,r,g⟩ := v.rule
  exact ⟨v.choose,v.unique,n,F,r,g.mono q⟩

theorem finish_spec (d : Axis V) (x : Input h B A D m) (a : Raw h B A D m F E u c)
    (t : TF.Unique E) :
    Ready d h B A D m (finish d D m A E u).result (c+120) ∧
      (finish d D m A E u).time ≤ (c+200)*(A.zone.card+1)^2 := by
  obtain ⟨G,v⟩ := a.stage d x
  obtain ⟨p,k⟩ := pins_spec d x v
  obtain ⟨u',l,r⟩ := pivot_ok x d
  refine ⟨⟨rfl,t,_,_,locked_extended x v.rule v.hidden v.uniform p rfl
    ⟨u'.mem,u'.nz⟩ l,v.good_pinned d p⟩,?_⟩
  change (pins d D m A (shaded d A D m E u)).time +
      (choose D A (Coordinates.order d A.zone)).time+32 ≤ _
  rw [r]
  ring_nf at k ⊢
  omega

end Coat

end
end FastLDMI.Arms.TJ
