import GMP.Near.Aggregate.Prices

/-!
# Routing a query from the source to its witness

The static method first issues all union roots. They are processed
in issuance order with one common exclusion reference.
-/

namespace GMP.Near.Aggregate

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Bins

variable {k : ℕ} {E Q T : Type} {x : Epoch}

abbrev Question (p : Method k) := (Source k × p.State) × Near.Row k
abbrev Request (p : Method k) (Q : Type) := Question p × Ask Q

def resolve (p : Method k) (a : Access E) (t : Small E Q T)
    (z : Request p Q × Joint E T) :=
  Cost.bind (p.ask z.1.1) fun r => run (hybrid a t) ((r,z.1.2),z.2)

theorem checkedResolve (p : Method k) (a : Access E) (t : Small E Q T) :
    Checked Bit (fun z => keep z.1 (resolve p a t z)) := by
  have first : Move Bit (fun z : Request p Q × Joint E T => ((z.1.2,z.2),z.1.1)) := by
    certify_cost
  have second : Move Bit (fun z : (Ask Q × Joint E T) × Question p × Reply =>
      (z.2.1,(z.2.2,z.1.1),z.1.2)) := by certify_cost
  have third : Move Bit (fun z : Question p × (Reply × Ask Q) × Joint E T × ℕ =>
      ((z.1,z.2.1.2),z.2.2)) := by certify_cost
  exact .pipe (.input first (.frame p.checkedAsk))
    (.output (.input second (.frame (checkedRun (hybrid a t)))) third)

def DirectLaw (side : Side Q T) (t : Small E Q T) (e : E) (c : Choice) (g : Graph)
    (P : ℕ → Prop) :=
  ∀ r : Entry, Cluster.Valid (count g) r.1 → small g r.1 = true → ∀ v, side.valid v →
    let z := t.call ((((c,side.data),e),r),v)
    side.valid z.1.1 ∧ Union.Result (scope g P r.1) z.1.2 ∧
      z.2+side.bank z.1.1 ≤ side.bank v+side.fee+(if z.1.2 = 0 then 0 else side.peak)

structure Linked (p : Method k) (C : ℕ) (s : Source k) (N : Network) : Prop where
  graph : N.g = (p.build s).1.1
  height : N.height = C*width s.1.1

def bill (C K D w : ℕ) (side : Side Q T) :=
  C*w + C*w*(17+K+D+side.fee+2+8)+4+(3*K*(C*w+1)+side.peak)

variable {f : Bool} {s : Source k} {q : Near.Row k} {N : Network} {R : Rule x}
    {S : Snapshot E} {c : Choice} {P : ℕ → Prop} {side : Side Q T} {p : Method k}
    {t : Small E Q T} {a : Access E} {A B K D C : ℕ} {v : Joint E T}

theorem resolve_spec (rates : Priced a A B K) (bound : ∀ z, (targetFormula.run z).2 ≤ D)
    (method : Near.Correct f p C) (ready : Ready s) (link : Linked p C s N)
    (legal : Legal s.1.1 s.1.2.1 q) (decision : Decision f s q N.g R S c P)
    (names : Honors x S a) (labels : Labels (file x.1) N.g)
    (valid : Valid N R S A B side v)
    (lists : DirectLaw side t (payload v.1) c N.g (eligible S c.2 P)) :
    let z := resolve p a t ((((s,(p.build s).1.2),q),c,side.data),v)
    Valid N R S A B side z.1.1 ∧ payload z.1.1.1 = payload v.1 ∧
    Union.Result (goal s q (eligible S c.2 P)) z.1.2 ∧
      z.2+holdings S A B K side z.1.1 ≤
        holdings S A B K side v + bill C K D (width s.1.1) side := by
  obtain ⟨_,_,_,_,ask⟩ := method.result _ ready
  obtain ⟨answer,len,work⟩ := ask q legal
  rw [← link.graph] at answer
  obtain ⟨after,eq,result,time⟩ := hybrid_spec rates bound answer decision names labels valid
    (t := t) (fun r seen => lists r (answer.valid _ _ seen))
  refine ⟨after,eq,result,?_⟩
  have paid := Nat.mul_le_mul_right (17+K+D+side.fee+2+8) len
  rw [price,link.height] at time
  simp only [resolve,Cost.bind,bill]
  omega

end GMP.Near.Aggregate
