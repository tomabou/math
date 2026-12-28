import GMP.Near.Aggregate.Split

/-!
# From a reply to a test on all rows of one rectangle

A gate only needs to be correct under the prescribed raw bit
and for pending rows outside the excluded color. This is also
the domain where the Schur correction is used.
-/

namespace GMP.Near.Aggregate

open GMP.Queries.Digit GMP.Near.Bins

variable {E : Type} {k : ℕ} {x : Epoch}

def available (S : Snapshot E) (d i : ℕ) :=
  S.active i ∧ (d = 0 ∨ S.color i ≠ S.key d)

def eligible (S : Snapshot E) (d : ℕ) (P : ℕ → Prop) (i : ℕ) :=
  P i ∧ available S d i

def goal (s : Source k) (q : Near.Row k) (P : ℕ → Prop) (i : ℕ) :=
  i < s.2.2.size ∧ (Near.row s i).1 = q.1 ∧ P i

structure Decision (f : Bool) (s : Source k) (q : Near.Row k) (g : Graph)
    (R : Rule x) (S : Snapshot E) (c : Choice) (P : ℕ → Prop) : Prop where
  valid : ∀ b, copy c b < R.copies
  ref : c.2 ≤ S.references
  test : ∀ b i, i < s.2.2.size → (Near.row s i).1 = q.1 →
    alpha f s.2.1 (Near.row s i) q = Cluster.flag (b = true) → available S c.2 i →
    ∀ u, member g u i → (R.Chosen (copy c b) u i ↔ P i)

variable {f : Bool} {s : Source k} {q : Near.Row k} {N : Network} {R : Rule x}
    {S : Snapshot E} {a : Reply} {c : Choice} {P : ℕ → Prop}

theorem Decision.permitted (h : Decision f s q N.g R S c P)
    (answer : Answer f s N.g q a) : Acceptable N R S a c :=
  fun u b seen => ⟨h.valid b,answer.valid u b seen,h.ref⟩

theorem Decision.agree (h : Decision f s q N.g R S c P)
    (answer : Answer f s N.g q a) (labels : Labels (file x.1) N.g)
    {u : ℕ} {b : Bool} (seen : issued a u b) (known : small N.g u = false) :
    Wanted N R S (target (c,u,b)) = scope N.g (eligible S c.2 P) u := by
  ext i
  constructor
  · rintro ⟨⟨v,path,yes⟩,live⟩
    have contains : Near.contains N.g u i := ⟨v,path,labels.has yes⟩
    obtain ⟨lt,rect,bit⟩ := answer.sound u b seen i contains
    exact ⟨contains,(h.test b i lt rect (bit known) live v (labels.has yes)).mp yes,live⟩
  rintro ⟨⟨v,path,member⟩,yes,live⟩
  obtain ⟨lt,rect,bit⟩ := answer.sound u b seen i ⟨v,path,member⟩
  exact ⟨⟨v,path,(h.test b i lt rect (bit known) live v member).mpr yes⟩,live⟩

theorem Decision.aligned (h : Decision f s q N.g R S c P)
    (answer : Answer f s N.g q a) (labels : Labels (file x.1) N.g)
    (A B K D e) :
    Aligned (picked N R S A B K D e a c) e N.g (eligible S c.2 P) :=
  ⟨fun _ good => good.1.1,fun _ good => good.2,fun _ seen known =>
    h.agree answer labels seen known⟩

theorem goal_eq {Q T : Type} {o : Job Choice (Active E)} {g : Graph}
    (answer : Answer f s g q o.a) (side : Side Q T) (P : ℕ → Prop) :
    (combine o side g P).somewhere = goal s q P := by
  ext i
  constructor
  · rintro ⟨u,b,seen,path,yes⟩
    obtain ⟨lt,rect,_⟩ := answer.sound u b seen i path
    exact ⟨lt,rect,yes⟩
  rintro ⟨lt,rect,yes⟩
  obtain ⟨u,b,seen,path⟩ := answer.covers i lt rect
  exact ⟨u,b,seen,path,yes⟩

end GMP.Near.Aggregate
