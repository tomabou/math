import GMP.Near.Bounds

/-!
# Deterministic near partitions, in both orientations

The exposed method contains the checked setup and query programs.
The single constant in its correctness theorem is independent of
the input, the sampling period and the jump base.
-/

namespace GMP.Near

open GMP.Cluster GMP.Near.Partition GMP.Queries.Digit

open GMP.Cost GMP.Reduction.ArrayCode

section Packaging
variable {k : ℕ}
    (p : Near.Source k → Run (Graph × Partition.State k))
    (q : Respond.Problem k → Run Reply)
    (hp : Checked Bit (fun v => keep v (p v)))
    (hq : Checked Bit (fun v => keep v (q v)))

@[noinline, nospecialize] def bundle (p : Near.Source k → Run (Graph × Partition.State k))
    (q : Respond.Problem k → Run Reply)
    (hp : Checked Bit (fun v => keep v (p v)))
    (hq : Checked Bit (fun v => keep v (q v))) : Method k where
  State := Partition.State k
  build := p
  ask v := q (Respond.call v)
  checkedBuild := hp
  checkedAsk := Respond.checkedCall hq

theorem package (f : Bool)
    (setup : ∃ A : ℕ, ∀ s, Near.Ready s →
      let w := p s
      let z := expand (s,w.1.2.1)
      Indexed f z w.1.1 w.1.2.2 ∧ w.2 ≤ A*bill f z)
    (query : ∃ B : ℕ, ∀ (z : Both k) g w r, Indexed f z g w → Legal z.1.1.1.1.1 z.1.1.R r →
      let v := q (Respond.problem z w r)
      Answer f z.1.1.1 g r v.1 ∧ v.1.size = Respond.factor f k*(z.x.H+1) ∧
        v.2 ≤ B*(z.x.H+1)) :
    ∃ C, Correct f (bundle p q hp hq) C := by
  obtain ⟨A,build⟩ := setup
  obtain ⟨B,ask⟩ := query
  obtain ⟨C,b⟩ := bounds f k A B
  refine ⟨C,lt_of_lt_of_le (by decide : 0 < 8100) b.height,?_⟩
  intro s h
  let w := p s
  let z := expand (s,w.1.2.1)
  obtain ⟨index,cost⟩ := build s h
  have graph : PhysicalGraph f z w.1.1 := index.toPhysicalGraph
  refine ⟨b.layout graph,b.count graph,b.records graph,b.build graph cost,?_⟩
  intro r legal
  obtain ⟨ok,size,work⟩ := ask z w.1.1 w.1.2.2 r index legal
  exact ⟨ok,b.query graph size work⟩

end Packaging

def partitions (f : Bool) (k : ℕ) : Method k :=
  bundle (Partition.build Bit f k) (Respond.answer Bit f k)
    (Partition.checkedBuild (F := Bit) f k) (Respond.checkedAnswer (F := Bit) f k)

theorem partitions_correct (f : Bool) (k : ℕ) : ∃ C, Correct f (partitions f k) C :=
  package (Partition.build Bit f k) (Respond.answer Bit f k)
    (Partition.checkedBuild (F := Bit) f k) (Respond.checkedAnswer (F := Bit) f k) f
    (Partition.build_spec Bit f k) (Respond.answer_spec Bit f k)

end GMP.Near
