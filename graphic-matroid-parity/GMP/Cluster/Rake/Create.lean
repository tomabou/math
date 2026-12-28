import GMP.Cluster.Rake.Allocate
import GMP.Cluster.Rake.Pass

/-!
# Producing the complete draft hierarchy

The number of rounds is computed by the same scalar doubling code as
in the outer algorithm. The result retains the expanded tree for later
vertex and incidence queries.
-/

namespace GMP.Cluster.Rake

open GMP.Cost GMP.Reduction.ArrayCode

def dimensions (n : ℕ) :=
  Cost.bind (Outer.bits n) fun w =>
  Cost.bind (Cost.add w 1) fun span =>
  Cost.bind (Cost.mul 8 span) fun r =>
  Cost.bind (Cost.mul 2 n) fun twice =>
  Cost.bind (Cost.add twice 1) fun count =>
  ret (count,r)

def pipeline (dim : ℕ → Run (ℕ × ℕ)) (init : Comb.Data → Run State)
    (exec : ℕ → ℕ → State → Run State) (d : Comb.Data) :=
  Cost.bind (dim d.1) fun p =>
  Cost.bind (init d) fun s =>
  exec p.1 p.2 s

def create := pipeline dimensions allocate run

abbrev Output := Comb.Data × State

def build (x : Input) : Run Output :=
  Cost.bind (Comb.setup x) fun d =>
  keep d (create d)

section Syntax

variable {F : Type} [Field F] [DecidableEq F]

theorem checkedDimensions : Checked F (fun d : Comb.Data => keep d (dimensions d.1)) := by
  have h := Outer.checkedBits (F := F) (E := Comb.Data) (.fst .arg)
  have rest : Checked F (fun z : Comb.Data × ℕ =>
      keep z.1 (Cost.bind (Cost.add z.2 1) fun span =>
        Cost.bind (Cost.mul 8 span) fun r =>
        Cost.bind (Cost.mul 2 z.1.1) fun twice =>
        Cost.bind (Cost.add twice 1) fun count =>
        ret (count,r))) := by
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    apply letKeep
    · certify_cost
    exact .value (by certify_cost)
  exact .pipe h rest

theorem checkedPipeline {dim : ℕ → Run (ℕ × ℕ)} {init : Comb.Data → Run State}
    {exec : ℕ → ℕ → State → Run State}
    (hd : Checked F (fun d : Comb.Data => keep d (dim d.1)))
    (hi : Checked F (fun d => keep d (init d)))
    (he : Checked F (fun z : (ℕ × ℕ) × State => exec z.1.1 z.1.2 z.2)) :
    Checked F (fun d => keep d (pipeline dim init exec d)) := by
  have mv : Move F (fun z : (ℕ × ℕ) × Comb.Data × State => (z.2.1,z.1,z.2.2)) := by
    certify_cost
  have first := Checked.input (Move.swap (X := Comb.Data) (Y := ℕ × ℕ)) (Checked.frame hi)
  have second := Checked.input mv (Checked.frame he)
  exact .pipe hd (.pipe first second)

theorem checkedCreate : Checked F (fun d => keep d (create d)) :=
  checkedPipeline checkedDimensions checkedAllocate checkedRun

theorem checkedBuild : Checked F (fun x => keep x (build x)) :=
  .pipe Comb.checkedSetup (.frame checkedCreate)

end Syntax

theorem dimensions_spec (n : ℕ) :
    (dimensions n).1 = (2*n+1,rounds n) ∧ (dimensions n).2 ≤ 16+9*Time.width n := by
  obtain ⟨eq,cost⟩ := Outer.bits_spec n
  simp only [dimensions,Cost.bind,Cost.add,Cost.mul,ret,eq]
  exact ⟨rfl,by omega⟩

def Plan (N H : ℕ) (f : Shape) (s : State) :=
  ∃ p, Complete N H f p ∧ ∀ i, Valid (2*N-1) i → draft s i = (p i).code

theorem pipeline_spec (dim : ℕ → Run (ℕ × ℕ)) (init : Comb.Data → Run State)
    (exec : ℕ → ℕ → State → Run State) (d : Comb.Data) (n w r N : ℕ)
    (hd : (dim d.1).1 = (N,r)) (cd : (dim d.1).2 ≤ 16+9*w)
    (ci : (init d).2 ≤ 229+320*n)
    (ce : (exec N r (init d).1).2 ≤ 1+r*(3+59*N))
    (hp : Plan N r (shapeOf d) (exec N r (init d).1).1) :
    let z := pipeline dim init exec d
    Plan N r (shapeOf d) z.1 ∧ z.2 ≤ 248+320*n+9*w+r*(3+59*N) := by
  simp only [pipeline,Cost.bind,hd]
  exact ⟨hp,by omega⟩

theorem create_spec (d : Comb.Data) (base : Base (2*d.1+1) (shapeOf d)) :
    let n := d.1
    let z := create d
    Plan (2*n+1) (rounds n) (shapeOf d) z.1 ∧
    z.2 ≤ 1400*(n+1)*(Time.width n+1) := by
  obtain ⟨hd,cd⟩ := dimensions_spec d.1
  obtain ⟨stored,ci⟩ := allocate_spec d
  have start : StageAt (2*d.1+1) (shapeOf d) 0 (allocate d).1 := by
    unfold StageAt
    rw [stored.current]
    exact ⟨zero_credit _,_,_,initial base,stored⟩
  obtain ⟨finish,ce⟩ := start.run (rounds d.1)
  have hp := finish.done
  rw [show 4*d.1+1 = 2*(2*d.1+1)-1 by omega] at hp
  obtain ⟨valid,cost⟩ := pipeline_spec dimensions allocate run d _ _ _ _ hd cd ci ce hp
  refine ⟨valid,cost.trans ?_⟩
  unfold rounds
  nlinarith

end GMP.Cluster.Rake
