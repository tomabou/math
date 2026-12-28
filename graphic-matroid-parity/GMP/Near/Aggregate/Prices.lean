import GMP.Near.Aggregate.Goal

/-!
# Complete aggregate lookup, prior to charging the partition traversal
-/

namespace GMP.Near.Aggregate

open GMP.Cost GMP.Near.Bins

variable {E Q T : Type} {k : ℕ} {x : Epoch}

def holdings (S : Snapshot E) (A B K : ℕ) (s : Side Q T) (v : Joint E T) :=
  balance S A B K v.1+s.bank v.2

def price (N : Network) (K D : ℕ) (s : Side Q T) (a : Reply) :=
  a.size*(17+K+D+s.fee+2+8)+3+(3*K*(N.height+1)+s.peak)

def Valid (N : Network) (R : Rule x) (S : Snapshot E) (A B : ℕ)
    (s : Side Q T) (v : Joint E T) :=
  Online N R S A B v.1 ∧ s.valid v.2

variable {f : Bool} {s : Source k} {q : Near.Row k} {N : Network} {R : Rule x}
    {S : Snapshot E} {a : Reply} {c : Choice} {P : ℕ → Prop} {side : Side Q T}
    {t : Small E Q T} {access : Access E} {A B K D : ℕ} {v : Joint E T}

private theorem choose (r n : ℕ) : (if r = 0 then 0 else n) ≤ n := by
  by_cases hz : r = 0 <;> simp [hz]

theorem hybrid_spec (rates : Priced access A B K)
    (bound : ∀ z, (targetFormula.run z).2 ≤ D)
    (answer : Answer f s N.g q a) (decision : Decision f s q N.g R S c P)
    (names : Honors x S access) (labels : Labels (file x.1) N.g)
    (valid : Valid N R S A B side v)
    (lists : side.Law t (payload v.1) a c N.g (eligible S c.2 P)) :
    let z := run (hybrid access t) ((a,c,side.data),v)
    Valid N R S A B side z.1.1 ∧ payload z.1.1.1 = payload v.1 ∧
    Union.Result (goal s q (eligible S c.2 P)) z.1.2 ∧
      z.2+holdings S A B K side z.1.1 ≤ holdings S A B K side v+price N K D side a := by
  let o := picked N R S A B K D (payload v.1) a c
  have paid := picked_law rates names labels (decision.permitted answer) bound (payload v.1)
  have aligned := decision.aligned answer labels A B K D (payload v.1)
  have law := combine_law paid aligned lists
  obtain ⟨state,out,time⟩ := run_spec law (v := v) ⟨⟨valid.1,rfl⟩,valid.2⟩
  rw [goal_eq (o := o) answer] at out
  refine ⟨⟨state.1.1,state.2⟩,state.1.2,out,time.trans ?_⟩
  simp only [combine,picked,holdings,price,Job.cost]
  rw [Nat.add_assoc (balance _ _ _ _ _+_) _ 3,Nat.add_assoc (balance _ _ _ _ _+_)]
  exact Nat.add_le_add_left (Nat.add_le_add_left (choose _ _) _) _

end GMP.Near.Aggregate
