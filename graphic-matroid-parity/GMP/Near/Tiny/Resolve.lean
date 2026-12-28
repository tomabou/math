import GMP.Near.Tiny.Side

/-!
# The combined query for a tiny physical threshold
-/

namespace GMP.Near.Tiny

open GMP.Near.Aggregate GMP.Near.Bins GMP.Near.Short

variable {E : Type} {k d' A B K D C H F : ℕ} {f rev : Bool} {s : Source k} {q : Near.Row k}
    {y : Feed} {U : Menu} {S : Snapshot E} {c : Choice} {P : ℕ → Prop}
    {z : Depot} {d : Cuts} {cols : Columns}

theorem restrict (h : Matches f s q y.1.2 U S c P)
    (tour : Exact f s q y.1.2 rev cols) :
    Matches f s q y.1.2 U S c (numeric y U c rev cols) ∧
    goal s q (eligible S c.2 (numeric y U c rev cols)) = goal s q (eligible S c.2 P) := by
  refine ⟨⟨h.valid,h.ref,?_⟩,?_⟩
  · intro b i lt rect eq ok
    exact (h.test b i lt rect eq ok).trans (h.small tour i lt rect ok).symm
  ext i
  constructor
  · rintro ⟨lt,rect,eq,ok⟩
    exact ⟨lt,rect,(h.small tour i lt rect ok).mp eq,ok⟩
  rintro ⟨lt,rect,eq,ok⟩
  exact ⟨lt,rect,(h.small tour i lt rect ok).mpr eq,ok⟩

variable {v : Joint E Register} {w : Shelf} {p : Method k}
    {a : Access E} {N : Network}

theorem answer (rates : Priced a A B K) (bound : ∀ z, (targetFormula.run z).2 ≤ D)
    (method : Near.Correct f p C) (ready : Ready s) (link : Linked p C s N)
    (legal : Near.Legal s.1.1 s.1.2.1 q)
    (h : Matches f s q y.1.2 U S c P) (tour : Exact f s q y.1.2 rev cols)
    (data : Certified d' y z d U w) (respond : Responds d' rev a H F)
    (names : Honors (z,d) S a) (records : Records y (file z)) (graph : N.g = y.1.1)
    (valid : Aggregate.Valid N data.ordered.rule S A B (side S w cols H F) v)
    (state : S.valid (Bins.payload v.1)) :
    let r := resolve p a (direct d' rev a) ((((s,(p.build s).1.2),q),c,cols),v)
    Aggregate.Valid N data.ordered.rule S A B (side S w cols H F) r.1.1 ∧
    Bins.payload r.1.1.1 = Bins.payload v.1 ∧
    Union.Result (goal s q (eligible S c.2 P)) r.1.2 ∧
      r.2+holdings S A B K (side S w cols H F) r.1.1 ≤
        holdings S A B K (side S w cols H F) v + bill C K D (Near.width s.1.1) (side S w cols H F) := by
  obtain ⟨test,eq⟩ := restrict h tour (y := y)
  have dec := test.decision data.ordered records
  have lists := data.law respond names state h.valid h.ref cols
  have labels := records.labels
  rw [← graph] at dec lists labels
  rw [← eq]
  exact resolve_spec rates bound method ready link legal dec names labels valid lists

end GMP.Near.Tiny
