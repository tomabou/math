import FastLDMI.Audit.Cells
import FastLDMI.Replay.Run
import FastLDMI.Tier.Install.Seal

/-!
# Provenance of the shared contact matrix

The finite table of row pointers and each finite row must have been
written. Array equality is used only in the proofs of these postconditions.
-/

open LDMI Matrix
namespace FastLDMI.Audit.CellOrigin
open Arbor Unroll Tier Tier.Install Pulse

noncomputable section
variable {V K A : Type} [DecidableEq V] [Field K] {k m : ℕ}

def Written (d : Axis V) (x : Pulse (V → A)) : Prop :=
  ∃ body : V → Pulse A, x = tab d body ∧
    (Cells.table d body).time = x.time ∧
    ∀ i, (Cells.table d body).result i = some (x.val i)

theorem tab_written (d : Axis V) (body : V → Pulse A) : Written d (tab d body) := by
  refine ⟨body,rfl,?_⟩
  rw [Cells.tab_exact]
  exact ⟨rfl,fun _ => rfl⟩

def Dense (d : Axis V) (M : Pulse (Matrix V V K)) : Prop :=
  ∃ rows : V → Pulse (V → K),
    (∀ i, Written d (rows i)) ∧
    (∀ i, (Cells.table d rows).result i = some (M.val i)) ∧
    (∀ i, (rows i).val = M.val i) ∧
    M.time = (Cells.table d rows).time + 2

omit [Field K] in
theorem fill_dense (d : Axis V) (body : V → V → Pulse K) :
    Dense d (Pulse.fill d d body) := by
  refine ⟨fun i => tab d (body i),fun i => tab_written d (body i),?_⟩
  rw [Cells.tab_exact]
  exact ⟨fun _ => rfl,fun _ => rfl,rfl⟩

omit [Field K] in
theorem Dense.slot (d : Axis V) {M : Pulse (Matrix V V K)} (h : Dense d M)
    (i j : V) :
    ∃ (rows : V → Pulse (V → K)) (line : V → Pulse K),
      M.time = (Cells.table d rows).time + 2 ∧
      (Cells.table d rows).result i = some (rows i).val ∧
      (rows i).time = (Cells.table d line).time ∧
      (Cells.table d line).result j = some (M.val i j) := by
  obtain ⟨rows,w,r,e,t⟩ := h
  obtain ⟨line,_,s,l⟩ := w i
  exact ⟨rows,line,t,(r i).trans (congrArg some (e i).symm),s.symm,
    (l j).trans (congrArg some (congrFun (e i) j))⟩

/-- A handle contains the current label vector and an existing dense
table. There is no expression for evaluating another masked handle. -/
def held (X : Matrix V V K) (y : Stripe V K) : Bed V K :=
  ⟨y.m,y.q,(View.mk y.m X).value⟩

theorem held_eq (X : Matrix V V K) (y : Stripe V K) :
    held X y = (Replay.Code.save y X).val := by
  have e : (View.mk y.m X).value = Replay.marked y.m X := by
    ext i j
    simp [View.value, View.request, View.Fetch.run, Replay.marked]
    split <;> rfl
  unfold held
  rw [e]
  rfl

/-- The saved read coincides with a nonrecursive label test and at
most one access to a row of the underlying contact table. -/
theorem held_read (X : Matrix V V K) (y : Stripe V K) (i j : V) :
    let z := (View.request K i j).run (View.mk y.m X)
    z.1 = (Pulse.cell (held X y).B i j).val ∧
    z.2 ≤ (Pulse.cell (held X y).B i j).time ∧
    z = if y.m i = y.m j then (0,5) else (X i j,7) := by
  obtain ⟨u,v⟩ := View.fetch (View.mk y.m X) i j
  refine ⟨u,v,?_⟩
  simp only [View.request,View.Fetch.run]
  split <;> rfl

theorem concrete_slot (d : Axis V) {M : Pulse (Matrix V V K)} (h : Dense d M)
    (y : Stripe V K) (i j : V) :
    ∃ (rows : V → Pulse (V → K)) (line : V → Pulse K),
      M.time = (Cells.table d rows).time + 2 ∧
      (Cells.table d rows).result i = some (rows i).val ∧
      (rows i).time = (Cells.table d line).time ∧
      some (Pulse.cell (held M.val y).B i j).val =
        (if y.m i = y.m j then some 0 else (Cells.table d line).result j) ∧
      ((View.request K i j).run (View.mk y.m M.val)).2 ≤
        (Pulse.cell (held M.val y).B i j).time := by
  obtain ⟨rows,line,t,w,s,r⟩ := Dense.slot d h i j
  obtain ⟨e,c,b⟩ := held_read M.val y i j
  refine ⟨rows,line,t,w,s,?_,c⟩
  rw [r,← e,b]
  split <;> rfl

end
end FastLDMI.Audit.CellOrigin
