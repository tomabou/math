import GMP.Panels.Device

/-!
# Capped sweeps with realized choices and permanent restrictions

A successful proposal can be replaced before committing. We only need
the replacement chain to be valid and one of its directions to cover a
proposed direction. A closure may then delete further choices. The plain
device has a concrete identity policy. The same analysis applies when a
caller supplies a realization and closure satisfying their local laws.
-/

namespace GMP.Panels

open UMP.Root UMP.Root.UnitStep UMP.Profile

variable {R X M T N K : Type} [Field K]

/-- A choice is a pair of queried indices followed by its witness at all lower levels. -/
abbrev Choice (R T : Type) := Path R T

def Satisfies (chain : N → R → R → T → Prop) (n : N) (p : Choice R T) : Prop :=
  chain n p.1.1 p.1.2 p.2

/-- Realization operates on a successful proposal, then closure operates
on the state produced by the actual rank-two update. -/
structure Policy (R M T N : Type) where
  realize : N × M → Choice R T → Choice R T
  close : N × M → N × M

def plain : Policy R M T N := ⟨fun _ p => p,id⟩

def Policy.nextState (f : Policy R M T N) (d : Device R M T N) (x : N × M)
    (p : Choice R T) : N × M :=
  f.close (d.commit x.1 x.2 p.1.1 p.1.2 p.2)

/-- Covers includes the common-entrance case and the unchanged case. -/
def Covers (v : R → X → K) (q p : Choice R T) : Prop :=
  Parallel (v q.1.1) (v p.1.1) ∨ Parallel (v q.1.1) (v p.1.2) ∨
  Parallel (v q.1.2) (v p.1.1) ∨ Parallel (v q.1.2) (v p.1.2)

def Persists (v : N → R → X → K) (n m : N) : Prop :=
  ∀ i j, Independent (v m i) (v m j) → Independent (v n i) (v n j)

theorem Persists.refl (v : N → R → X → K) (n : N) : Persists v n n := fun _ _ h => h

theorem Persists.trans {v : N → R → X → K} {n m k : N}
    (h : Persists v n m) (g : Persists v m k) : Persists v n k :=
  fun i j hij => h _ _ (g i j hij)

structure Legit (d : Device R M T N) (v : N → R → X → K) (ok : N → M → Prop)
    (chain : N → R → R → T → Prop) (f : Policy R M T N) : Prop where
  realize : ∀ x p, ok x.1 x.2 → Satisfies chain x.1 p →
    Satisfies chain x.1 (f.realize x p) ∧ Covers (v x.1) p (f.realize x p)
  closure : ∀ x, ok x.1 x.2 →
    ok (f.close x).1 (f.close x).2 ∧ Persists v x.1 (f.close x).1 ∧ d.fund (f.close x) ≤ d.fund x

theorem plain_legit (d : Device R M T N) (v : N → R → X → K) (ok : N → M → Prop)
    (chain : N → R → R → T → Prop) : Legit d v ok chain plain :=
  ⟨fun _ _ _ hp => ⟨hp,.inl (fun _ _ => mul_comm _ _)⟩,
    fun _ hx => ⟨hx,.refl _ _,le_rfl⟩⟩

variable {d : Device R M T N} {v : N → R → X → K} {ok : N → M → Prop}
    {chain : N → R → R → T → Prop} {f : Policy R M T N}

/-- A proposal that has been handled cannot become independent again. -/
theorem Covers.killed {r s : R → X → K} {z p : Choice R T} (cover : Covers r z p)
    (step : Progress r s p.1.1 p.1.2) :
    ¬ Independent (s z.1.1) (s z.1.2) := by
  intro h
  have hi := liveLeft h
  have hj := liveLeft (swap h)
  rcases cover with h | h | h | h
  · exact (independent_iff _ _).mp (step.left _ hi) h
  · exact (independent_iff _ _).mp (step.right _ hi) h
  · exact (independent_iff _ _).mp (step.left _ hj) h
  · exact (independent_iff _ _).mp (step.right _ hj) h

theorem Legit.advance (policy : Legit d v ok chain f) (model : Model d v ok chain)
    (x : N × M) (z : Choice R T) (hx : ok x.1 x.2) (hz : Satisfies chain x.1 z) :
    let p := f.realize x z
    let y := f.nextState d x p
    Satisfies chain x.1 p ∧ ok y.1 y.2 ∧ Persists v x.1 y.1 ∧
      ¬ Independent (v y.1 z.1.1) (v y.1 z.1.2) ∧ d.fund y ≤ d.fund x := by
  obtain ⟨hp,covers⟩ := policy.realize x z hx hz
  let p := f.realize x z
  have step := model.step x.1 x.2 p.1.1 p.1.2 p.2 hx hp
  obtain ⟨valid,keep,cost⟩ := policy.closure _ step.valid
  exact ⟨hp,valid,fun i j h => step.progress.ties _ _ (keep i j h),
    fun h => covers.killed step.progress (keep _ _ h),cost.trans step.fund⟩

/-- The record of committed choices replays on the evolving numerical tables. -/
inductive Replay (d : Device R M T N) (f : Policy R M T N) (ok : N → M → Prop)
    (chain : N → R → R → T → Prop) : N → List (Choice R T) → N → Prop where
  | nil (n : N) : Replay d f ok chain n [] n
  | cons {x : N × M} {p : Choice R T} {ps : List (Choice R T)} {n : N}
      (hx : ok x.1 x.2) (hp : Satisfies chain x.1 p)
      (tail : Replay d f ok chain (f.nextState d x p).1 ps n) :
      Replay d f ok chain x.1 (p::ps) n

structure Batch (R M T N : Type) where
  final : N × M
  chosen : List (Choice R T)
  attempts : ℕ

def sweep (d : Device R M T N) (f : Policy R M T N) :
    List (R × R) → ℕ → N × M → Batch R M T N
  | [], _, x => ⟨x,[],0⟩
  | _::_, 0, x => ⟨x,[],0⟩
  | (i,j)::qs, cap+1, x =>
    let z := (d.read x.1).ask x.2 i j
    match z.out with
    | none =>
      let rest := sweep d f qs (cap+1) (x.1,z.state)
      ⟨rest.final,rest.chosen,z.attempts+rest.attempts⟩
    | some t =>
      let y := (x.1,z.state)
      let p := f.realize y ((i,j),t)
      let rest := sweep d f qs cap (f.nextState d y p)
      ⟨rest.final,p::rest.chosen,z.attempts+rest.attempts⟩

structure Summary (d : Device R M T N) (v : N → R → X → K) (ok : N → M → Prop)
    (chain : N → R → R → T → Prop) (f : Policy R M T N)
    (queries : List (R × R)) (cap : ℕ) (x : N × M) (b : Batch R M T N) : Prop where
  valid : ok b.final.1 b.final.2
  legal : Replay d f ok chain x.1 b.chosen b.final.1
  limit : b.chosen.length ≤ cap
  persist : Persists v x.1 b.final.1
  exhausted : b.chosen.length < cap → ∀ i j, (i,j) ∈ queries →
    ¬ Independent (v b.final.1 i) (v b.final.1 j)
  attempts : b.attempts + 2 * d.fund b.final ≤
    2 * d.fund x + b.chosen.length * d.depth

theorem Model.sweep (model : Model d v ok chain) (policy : Legit d v ok chain f)
    (qs : List (R × R)) (cap : ℕ) (x : N × M) (hx : ok x.1 x.2) :
    Summary d v ok chain f qs cap x (sweep d f qs cap x) := by
  induction qs generalizing cap x with
  | nil =>
    rw [GMP.Panels.sweep]
    exact ⟨hx,.nil _,Nat.zero_le _,.refl _ _,by simp,by simp⟩
  | cons head qs ih =>
    obtain ⟨i,j⟩ := head
    cases cap with
    | zero =>
      rw [GMP.Panels.sweep]
      exact ⟨hx,.nil _,le_rfl,.refl _ _,by simp,by simp⟩
    | succ cap =>
      let z := (d.read x.1).ask x.2 i j
      let y := (x.1,z.state)
      have g : Check (d.read x.1) (v x.1) (ok x.1) (chain x.1) x.2 i j z :=
        (model.check _).run _ hx i j
      have cost : z.attempts + 2 * d.fund y ≤ 2 * d.fund x +
          if z.out.isSome then d.depth else 0 := by rw [← model.depth x.1]; exact g.cost
      rw [GMP.Panels.sweep]
      dsimp only
      change Summary _ _ _ _ _ _ _ _ (match z.out with
        | none =>
          let rest := GMP.Panels.sweep d f qs (cap+1) y
          ⟨rest.final,rest.chosen,z.attempts+rest.attempts⟩
        | some t =>
          let p := f.realize y ((i,j),t)
          let rest := GMP.Panels.sweep d f qs cap (f.nextState d y p)
          ⟨rest.final,p::rest.chosen,z.attempts+rest.attempts⟩)
      cases out : z.out with
      | none =>
        have tail := ih (cap+1) y g.valid
        refine ⟨tail.valid,tail.legal,tail.limit,tail.persist,?_,?_⟩
        · intro under a b hab
          rcases List.mem_cons.mp hab with eq | later
          · cases eq
            exact fun h => g.miss out (tail.persist _ _ h)
          · exact tail.exhausted under a b later
        · rw [out] at cost
          simp only [Option.isSome_none,Bool.false_eq_true,ite_false] at cost
          have recCost := tail.attempts
          dsimp only
          omega
      | some t =>
        let p := f.realize y ((i,j),t)
        let w := f.nextState d y p
        obtain ⟨hp,hw,kept,dead,spent⟩ :=
          policy.advance model y ((i,j),t) g.valid (g.hit t out)
        have tail := ih cap w hw
        refine ⟨tail.valid,.cons (x := y) g.valid hp tail.legal,
          Nat.succ_le_succ tail.limit,kept.trans tail.persist,?_,?_⟩
        · intro under a b hab
          rcases List.mem_cons.mp hab with eq | later
          · cases eq
            exact fun h => dead (tail.persist _ _ h)
          · exact tail.exhausted (Nat.lt_of_succ_lt_succ under) a b later
        · rw [out] at cost
          simp only [Option.isSome_some,ite_true] at cost
          have recCost := tail.attempts
          change d.fund w ≤ d.fund y at spent
          change z.attempts + (GMP.Panels.sweep d f qs cap w).attempts +
            2 * d.fund (GMP.Panels.sweep d f qs cap w).final ≤ 2 * d.fund x +
            (GMP.Panels.sweep d f qs cap w).chosen.length.succ * d.depth
          rw [Nat.succ_mul (GMP.Panels.sweep d f qs cap w).chosen.length d.depth]
          omega

/-- The sweep starts from the empty registry. A stop before
the cap rules out all queried regular chains in the updated rectangles. -/
theorem Model.batch (model : Model d v ok chain) (policy : Legit d v ok chain f)
    (qs : List (R × R)) (cap : ℕ) (n : N) :
    let result := GMP.Panels.sweep d f qs cap (d.initial n)
    Replay d f ok chain n result.chosen result.final.1 ∧
    result.chosen.length ≤ cap ∧
    result.attempts ≤ 2 * d.capacity + result.chosen.length * d.depth ∧
    (result.chosen.length < cap → ∀ i j, (i,j) ∈ qs →
      ¬ ∃ p, chain result.final.1 i j p) := by
  have g := model.sweep policy qs cap (d.initial n) (model.check n).start
  refine ⟨g.legal,g.limit,?_,?_⟩
  · have bound := model.bound (d.initial n)
    have cost := g.attempts
    omega
  · rintro under i j hij ⟨p,hp⟩
    exact g.exhausted under i j hij ((model.check _).sound _ _ p hp)

end GMP.Panels
