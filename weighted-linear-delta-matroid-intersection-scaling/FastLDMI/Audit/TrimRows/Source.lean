import FastLDMI.Audit.TrimRows.Search
import FastLDMI.DTree.Dynamic

/-! Receipts record the matrix output together with the time of the operation that produced it. Each distinct source in the driver contains a fully written table. The existential witness is used only in this proof. -/

namespace FastLDMI.Audit.TrimRows
open LDMI Blocking MM
open scoped Matrix
noncomputable section

variable {T I K A : Type}

variable {V : Type} [DecidableEq V] [Field K]

def Filled (q : Result (LDMI.Mat V K)) : Prop :=
  ∃ (d : DTree.Index V) (f : V → V → Result K),
    (d.table f).value = q.value ∧ (d.table f).cost ≤ q.cost

theorem Filled.weaken {x : Result (LDMI.Mat V K)} {t : ℕ}
    (p : Filled x) (h : x.cost ≤ t) : Filled ⟨x.value,t⟩ := by
  obtain ⟨d,f,e,w⟩ := p
  exact ⟨d,f,e,w.trans h⟩

theorem Filled.minimum [Fintype V] {x : Result (LDMI.Mat V K)} (p : Filled x) :
    let n := Fintype.card V
    8+(20+7*n)*n ≤ x.cost := by
  obtain ⟨d,f,_,w⟩ := p
  have b : (d.table f).cost = 8+(20+7*Fintype.card V)*Fintype.card V+
      ∑ i, ∑ j, (f i j).cost := by
    simp only [DTree.Index.table,DTree.Index.cost,d.length,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,smul_eq_mul]
    ring
  rw [b] at w
  exact (Nat.le_add_right _ _).trans w

theorem write_filled (a : Axis V) {n : ℕ} (e : V ≃ Fin n) (B : MM.Schur.Sq K n) :
    Filled (AxisPivot.write a e B) :=
  ⟨DTree.Index.ofAxis a,fun i j => ⟨B (e i) (e j),4⟩,rfl,le_rfl⟩

open MM.Schur

variable [DecidableEq K]

theorem pivot_filled (g : Kernels) (a : Axis V) (M : LDMI.Mat V K) (s : Finset V) :
    let b := AxisPivot.run g a M s
    Filled (V:=V) (K:=K) ⟨b.value.2,b.cost⟩ := by
  let e := Emit.axisCode a
  let x := AxisPivot.packRun e.value M
  let b := AxisPivot.markRun e.value s
  let z := compressed g.wide g.menu b.value x.value
  let y := AxisPivot.write a e.value z.value.2
  apply (write_filled a e.value z.value.2).weaken
  change y.cost ≤ 1+e.cost+2+x.cost+2+b.cost+2+4+z.cost+1+3+y.cost+1+2
  omega

open FixedFrames

variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I]

theorem advance_filled (c : Device T I) (M : Table T I K) (live : Finset T)
    (a : Fixed.Move T I) :
    let u := Fixed.advanceState c.g c.tt c.ii M live a
    Filled (V:=Axes T I) (K:=K) ⟨u.value.1,u.cost⟩ := by
  let m := Fixed.request c.tt c.ii a.terminals a.pairs
  let b := AxisPivot.run c.g (c.tt.sum (c.ii.sum c.ii)) M m.value
  let l := Fixed.remove c.tt live a.terminals
  apply (pivot_filled c.g (c.tt.sum (c.ii.sum c.ii)) M m.value).weaken
  change b.cost ≤ m.cost+b.cost+l.cost+5
  omega

end
end FastLDMI.Audit.TrimRows
