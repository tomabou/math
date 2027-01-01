import LDMI.Run

/-!
# Passing a saved reference across a subprogram

The only overhead in this pattern is a pair of projections, a pair allocation
and three sequential moves. Equality with the ordinary interpreter, including
the trace length, derives the count of seven from the machine semantics.
-/

namespace FastLDMI.Splice
open LDMI

variable {K W A B C D E : Type} {o : Ops K W}
variable {f : A → E × B} {g : E × C → D} {h : B → C}

abbrev Relation (A B : Type) := A → B → ℕ → Prop

def observe (c : Code o h) : Relation B C :=
  fun x y s => y = (c.run x).value ∧ s = (c.run x).time

variable (p : Code o f) (q : Code o g)

def assemble (c : Code o h) : Code o (fun x => g ((f x).1, h (f x).2)) := by
  let l : Code o (@Prod.fst E B) := .atom .pairL
  let r : Code o (@Prod.snd E B) := .atom .pairR
  let s := p.seq ((l.pair (r.seq c)).seq q)
  exact s

def exec (r : Relation B C) (x : A) (y : D) (t : ℕ) : Prop :=
  let a := p.run x
  ∃ z s, r a.value.2 z s ∧
    let b := q.run (a.value.1, z)
    y = b.value ∧ t = a.time + s + b.time + 7

theorem assemble_run (c : Code o h) (x : A) (y : D) (t : ℕ) :
    exec p q (observe c) x y t ↔
      y = ((assemble p q c).run x).value ∧ t = ((assemble p q c).run x).time := by
  unfold exec observe assemble
  simp only [Code.run, Atom.fire, Execution.single, Execution.count, List.length_cons,
    List.length_nil]
  constructor
  · rintro ⟨z, s, ⟨rfl, rfl⟩, hy, ht⟩
    exact ⟨hy, by omega⟩
  · rintro ⟨hy, ht⟩
    exact ⟨_, _, ⟨rfl, rfl⟩, hy, by omega⟩

theorem assemble_iff (c : Code o h) (x : A) (y : D) (t : ℕ) :
    exec p q (observe c) x y t ↔
      ∃ r, (assemble p q c).Exec x r ∧ y = r.value ∧ t = r.trace.length := by
  rw [assemble_run]
  constructor
  · intro h
    obtain ⟨r, hr, _⟩ := (assemble p q c).total x
    rw [Code.run_eq hr] at h
    exact ⟨r, hr, h⟩
  · rintro ⟨r, hr, hy, ht⟩
    rw [Code.run_eq hr]
    exact ⟨hy, ht⟩

theorem run_limits {u : A → B} (c : Code o u) (x : A) :
    (c.run x).value = u x ∧ (c.run x).time ≤ c.bound := by
  obtain ⟨r, h, _⟩ := c.total x
  rw [Code.run_eq h]
  exact ⟨(Code.limits h).1, (Code.limits h).2.1⟩

def duration (x : A) (z : C) (s : ℕ) : ℕ :=
  (p.run x).time + s + (q.run ((f x).1, z)).time + 7

theorem duration_le (x : A) (z : C) (s : ℕ) :
    duration p q x z s ≤ s + (p.bound + q.bound + 7) := by
  have a := (run_limits p x).2
  have b := (run_limits q ((f x).1, z)).2
  unfold duration
  omega

theorem exec_iff (r : Relation B C) (x : A) (y : D) (t : ℕ) :
    exec p q r x y t ↔
      ∃ z s, r (f x).2 z s ∧ y = g ((f x).1, z) ∧ t = duration p q x z s := by
  unfold exec
  dsimp only
  rw [(run_limits p x).1]
  refine exists_congr fun z => exists_congr fun s => and_congr_right fun _ => ?_
  rw [(run_limits q ((f x).1, z)).1]
  rfl

/-- The accepted answer, its cost and uniqueness are bound together. -/
def Verified (r : Relation A B) (x : A) (Spec : B → Prop) (cap : ℕ) : Prop :=
  (∃! z : B × ℕ, r x z.1 z.2) ∧
    ∀ z s, r x z s → Spec z ∧ s ≤ cap

theorem transfer {r : Relation B C} {x : A} {Spec : C → Prop} {Post : D → Prop}
    {cap extra : ℕ} (middle : Verified r (f x).2 Spec cap)
    (correct : ∀ z, Spec z → Post (g ((f x).1, z)))
    (cost : p.bound + q.bound + 7 ≤ extra) :
    Verified (exec p q r) x Post (cap + extra) := by
  obtain ⟨⟨⟨z,s⟩, run, uniq⟩, spec⟩ := middle
  constructor
  · refine ⟨(g ((f x).1,z), duration p q x z s), (exec_iff ..).mpr ⟨z,s,run,rfl,rfl⟩, ?_⟩
    rintro ⟨y,t⟩ ran
    obtain ⟨z',s',h,hy,ht⟩ := (exec_iff ..).mp ran
    have eq : (z',s') = (z,s) := uniq _ h
    cases eq
    exact Prod.ext hy ht
  · intro y t ran
    obtain ⟨z',s',h,rfl,rfl⟩ := (exec_iff ..).mp ran
    obtain ⟨opt,small⟩ := spec _ _ h
    exact ⟨correct _ opt, (duration_le p q x z' s').trans (Nat.add_le_add small cost)⟩

end FastLDMI.Splice
