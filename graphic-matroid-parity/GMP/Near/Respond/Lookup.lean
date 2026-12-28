import GMP.Near.Respond.Read

/-!
# Semantics and cost of the lookup phase
-/

namespace GMP.Near.Respond

open GMP.Cluster GMP.Cost GMP.Near.Fixed GMP.Near.Visit GMP.Near.Codec GMP.Near.Route
open GMP.Near.Sample GMP.Near.Partition GMP.Reduction.ArrayCode

abbrev Values := Tokens × Array ℕ × Array ℕ
abbrev Data (k : ℕ) := Problem k × Values

def ticket {k : ℕ} (v : Data k) := request ((v.1,v.2.1),v.2.2.1)

def one {k : ℕ} (v : Data k) : Codec.Entry k :=
  (first ((v.1,v.2.1),v.2.2.1),left v.1.q)

def two {k : ℕ} (v : Data k) (j l : ℕ) : Codec.Entry k :=
  (Cascade.Trace.book k (ticket v) v.2.2.2 j l,right v.1.q)

structure Solved {k : ℕ} (f : Bool) (v : Data k) (R K : ℕ) : Prop where
  base : Valid f v.1 R K
  marks : MarksAt f v.1 v.2.1
  known : Loaded v.1.z.x R (!f) (one v)
  found : Cascade.Trace.Located k (ticket v) v.2.2.2

variable {k R K i j l A B C : ℕ} {f : Bool} {p : Problem k} {v : Data k}
  {t : Tokens} {a : Array ℕ}

theorem Solved.loaded (s : Solved f v R K) (hj : j < steps (arity k) v.1.z.x.H)
    (pos : Cascade.Trace.host k (ticket v,j) ≠ 0) (hl : l < 160) :
    Loaded v.1.z.y v.1.z.M (!f) (two v j l) :=
  ⟨s.found j hj pos l hl,s.base.second,s.marks.2⟩

theorem Valid.direct (h : Valid f p R K) (m : MarksAt f p t) :
    Cascade.ValidDirect k R K (start (p,t)) := by
  refine ⟨h.table.first,h.enough,h.owner,?_⟩
  intro i hi
  change Cluster.Valid p.z.x.N (atRank (0,t.1) i)
  rw [m.1 _ hi]
  exact h.first.rank h.sound.graph _ _

theorem Valid.trace (h : Valid f p R K) (m : MarksAt f p t)
    (aok : Visit.Index p.z.x R (arity k) (Respond.first ((p,t),a))) :
    Cascade.Trace.Ready k R K (request ((p,t),a)) := by
  refine ⟨h.table,h.progress,aok,?_,h.enough,h.fit⟩
  intro i hi
  change Cluster.Valid p.z.y.N (atRank (0,t.2) i)
  rw [m.2 _ hi]
  exact h.second.rank h.next.graph _ _

theorem stages_spec {u : Problem k → Run Tokens}
    {q : Cascade.Direct → Run (Array ℕ)} {r : Cascade.Trace.Request → Run (Array ℕ)}
    (h : Valid f p R K)
    (marks : MarksAt f p (u p).1 ∧ (u p).2 ≤ A)
    (direct : ∀ z, Cascade.ValidDirect k R K z →
      Visit.Index z.1.1 R (arity k) (Cascade.directBook z (q z).1) ∧
        (q z).2 ≤ B*(z.1.1.H+1))
    (cascade : ∀ g, Cascade.Trace.Ready k R K g →
      Cascade.Trace.Located k g (r g).1 ∧ (r g).2 ≤ C*(g.z.x.H+1)) :
    let a := stages u q r p
    Solved f (p,a.1) R K ∧ a.2 ≤ (A+B+C+2)*(p.z.x.H+1) := by
  let m := (p,(u p).1)
  let z := (m,(q (start m)).1)
  obtain ⟨look,cost⟩ := direct _ (h.direct marks.1)
  obtain ⟨found,work⟩ := cascade _ (h.trace (a := z.2) marks.1 look)
  simp only [stages,stage,Cost.bind,keep]
  refine ⟨⟨h,marks.1,⟨look,h.first,marks.1.1⟩,found⟩,?_⟩
  change (q (start m)).2 ≤ B*(p.z.x.H+1) at cost
  change (r (request z)).2 ≤ C*(p.z.x.H+1) at work
  change (u p).2+((q (start m)).2+(r (request z)).2+1)+1 ≤ _
  have endCost := marks.2.trans (Nat.le_mul_of_pos_right A (by omega : 0 < p.z.x.H+1))
  simp only [Nat.add_mul]
  omega

theorem read_spec (F : Type) [Field F] [DecidableEq F] (f : Bool) (k : ℕ) :
    ∃ C : ℕ, ∀ p : Problem k, ∀ R K, Valid f p R K →
      let v := read F f k p
      Solved f (p,v.1) R K ∧ v.2 ≤ C*(p.z.x.H+1) := by
  obtain ⟨A,a⟩ := tokens_spec F f k
  obtain ⟨B,b⟩ := Cascade.direct_spec F k
  obtain ⟨C,c⟩ := Cascade.Trace.query_spec F k
  refine ⟨A+B+C+2,?_⟩
  intro p R K h
  exact stages_spec (u := tokens F f k) (q := Cascade.direct F k)
    (r := Cascade.Trace.query F k) h (a p) (b R K) (c R K)

end GMP.Near.Respond
