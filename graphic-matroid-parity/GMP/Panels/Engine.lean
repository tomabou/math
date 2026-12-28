import GMP.Panels.Probe

/-!
# A deterministic stack of delayed comparisons

The runtime state has no field towers. A positive result returns the row pair
at every rectangle down to the active sources. A negative result preserves
the amended lower registries. The potential is the sum of pending counts
and color counts. Charging twice its decrease pays for retries with no
multiplicative loss in the depth.
-/

namespace GMP.Panels

open UMP.Root UMP.Root.UnitStep

variable {R J X M T K : Type} [Field K]

structure Answer (M T : Type) where
  state : M
  out : Option T
  attempts : ℕ

structure Engine (R M T : Type) where
  start : M
  front : M → Front R
  bank : M → ℕ
  depth : ℕ
  ask : M → R → R → Answer M T

/-- A genuine failed attempt has strictly positive surplus in its
potential decrease. The caller uses this surplus to pay for its retry. -/
structure Check (q : Engine R M T) (v : R → X → K) (ok : M → Prop)
    (chain : R → R → T → Prop) (s : M) (i j : R) (z : Answer M T) : Prop where
  valid : ok z.state
  change : (q.front s).Refines (q.front z.state)
  hit : ∀ p, z.out = some p → chain i j p
  miss : z.out = none → ¬ Independent (v i) (v j)
  cost : z.attempts + 2 * q.bank z.state ≤
    2 * q.bank s + if z.out.isSome then q.depth else 0
  drop : z.out = none → (q.front s).Request i j →
    z.attempts + 2 * q.bank z.state < 2 * q.bank s

structure Verified (q : Engine R M T) (v : R → X → K) (ok : M → Prop)
    (chain : R → R → T → Prop) : Prop where
  start : ok q.start
  front : ∀ s, ok s → (q.front s).Valid v
  sound : ∀ i j p, chain i j p → Independent (v i) (v j)
  run : ∀ s, ok s → ∀ i j, Check q v ok chain s i j (q.ask s i j)

variable {q : Engine R M T} {v : R → X → K} {ok : M → Prop}
    {chain : R → R → T → Prop}

/-- In particular, a failed comparison excludes *all* possible choices below. -/
theorem Verified.success_iff (h : Verified q v ok chain) (s : M) (hs : ok s) (i j : R) :
    (q.ask s i j).out.isSome = true ↔ ∃ p, chain i j p := by
  have g := h.run s hs i j
  cases e : (q.ask s i j).out with
  | none => exact ⟨by simp,fun ⟨p,hp⟩ => (g.miss e (h.sound _ _ _ hp)).elim⟩
  | some p => exact ⟨fun _ => ⟨p,g.hit p e⟩,fun _ => rfl⟩

theorem Verified.iff_independent (h : Verified q v ok chain) (s : M) (hs : ok s) (i j : R) :
    (q.ask s i j).out.isSome = true ↔ Independent (v i) (v j) := by
  have g := h.run s hs i j
  cases e : (q.ask s i j).out with
  | none => exact ⟨by simp,fun ind => (g.miss e ind).elim⟩
  | some p => exact ⟨fun _ => h.sound _ _ _ (g.hit p e),fun _ => rfl⟩

/-- No panel search is needed at a source. -/
def origin [DecidableEq R] (a : R → Bool) : Engine R Unit Unit where
  start := ()
  front _ := .initial a
  bank _ := 0
  depth := 0
  ask _ i j := ⟨(), if (Front.initial a).Request i j then some () else none,0⟩

def OriginPath (a : R → Bool) (i j : R) (_ : Unit) : Prop :=
  a i = true ∧ a j = true ∧ i ≠ j

theorem origin_verified [DecidableEq R] (a : R → Bool) :
    Verified (origin a) (source Bit a) (fun _ => True) (OriginPath a) := by
  have valid := Front.initial_valid a Bit
  refine ⟨trivial,fun _ _ => valid,?_,?_⟩
  · rintro i j _ ⟨hi,hj,hij⟩
    exact source_pair Bit hi hj hij
  · intro s _ i j
    by_cases h : (Front.initial a).Request i j
    · simp only [origin,h,ite_true]
      exact ⟨trivial,.refl _,fun _ _ => h,by simp,by simp,by simp⟩
    · simp only [origin,h,ite_false]
      exact ⟨trivial,.refl _,by simp,fun _ ind => h (valid.request ind),by simp,
        fun _ r => (h r).elim⟩

abbrev Path (R T : Type) := (R × R) × T
abbrev Registry (J M : Type) := Front J × M

def Chain (A : Table R J) (lower : R → R → T → Prop) (i j : J) (path : Path R T) : Prop :=
  Cross (A i) (A j) path.1.1 path.1.2 ∧ lower path.1.1 path.1.2 path.2

def Event.child : Event R → Option (R × R)
  | .down a b => some (a,b)
  | _ => none

theorem Event.child_none {e : Event R} (h : e.child = none) : e.miss := by
  cases e <;> simp_all [child,miss]

theorem Event.child_some {e : Event R} {x : R × R} (h : e.child = some x) :
    e = .down x.1 x.2 := by
  cases e <;> simp_all [child]
  cases h
  exact ⟨rfl,rfl⟩

section Step

variable [DecidableEq R] [DecidableEq J]

/-- The implementation may obtain pending-row searches from a data structure. -/
abbrev Index (R : Type) := Front R → Search R

def walk (q : Engine R M T) (A : Table R J) (find : Index R) (i j : J)
    (u : Front J) : ℕ → M → Answer (Registry J M) (Path R T)
  | 0, s => ⟨(u,s),none,0⟩
  | fuel+1, s =>
    let low := q.front s
    let trial := attempt low (find low) (A i) (A j)
    match trial.child with
    | none => ⟨(trial.act u i j,s),none,1⟩
    | some (a,b) =>
      let z := q.ask s a b
      match z.out with
      | some p => ⟨(u,z.state),some ((a,b),p),z.attempts+1⟩
      | none =>
        let t := walk q A find i j u fuel z.state
        ⟨t.state,t.out,z.attempts+1+t.attempts⟩

variable [Fintype J]

def Engine.extend (q : Engine R M T) (A : Table R J) (find : Index R) :
    Engine J (Registry J M) (Path R T) where
  start := (.initial (fun _ => true),q.start)
  front := Prod.fst
  bank x := x.1.mass + q.bank x.2
  depth := q.depth + 1
  ask x i j :=
    if x.1.Request i j then walk q A find i j x.1 (q.bank x.2+1) x.2
    else ⟨x,none,0⟩

theorem Engine.bank_bound (q : Engine R M T) (A : Table R J)
    (find : Index R) (s : Registry J M) :
    (q.extend A find).bank s ≤ q.bank s.2 + 2 * Fintype.card J := by
  change s.1.mass + q.bank s.2 ≤ _
  have := s.1.mass_le
  omega

end Step

section Correctness

variable [Fintype R]

def Stage (q : Engine R M T) (σ : Bit →+* K) (v : R → X → K) (A : Table R J)
    (ok : M → Prop) (s : Registry J M) : Prop :=
  ok s.2 ∧ Good σ v A (q.front s.2) s.1

variable [DecidableEq R] [DecidableEq J] [Fintype J]

private theorem walk_correct (h : Verified q v ok chain) (σ : Bit →+* K)
    (A : Table R J) (find : Index R) (law : ∀ s, SearchLaw s (find s))
    (i j : J) (u : Front J) (req : u.Request i j) (fuel : ℕ) (s : M)
    (hs : Stage q σ v A ok (u,s)) (enough : q.bank s < fuel) :
    Check (q.extend A find) (next σ v A) (Stage q σ v A ok) (Chain A chain)
      (u,s) i j (walk q A find i j u fuel s) := by
  induction fuel generalizing s with
  | zero => omega
  | succ fuel ih =>
    have good : Good σ v A (q.front s) u := hs.2
    have trial := attempt_correct (law (q.front s)) (A i) (A j)
    generalize he : attempt (q.front s) (find (q.front s)) (A i) (A j) = e at trial
    rw [walk]
    dsimp only
    rw [he]
    cases hx : e.child with
    | none =>
      have miss := Event.child_none hx
      have drop := Event.drop miss req
      refine ⟨⟨hs.1,trial.update good req⟩,e.refines u i j,by simp,
        fun _ => trial.fail good req miss,?_,?_⟩
      · simp only [Engine.extend,Option.isSome_none,Bool.false_eq_true,ite_false]
        omega
      · simp only [Engine.extend]
        intros
        omega
    | some ab =>
      obtain ⟨a,b⟩ := ab
      rw [Event.child_some hx] at trial
      obtain ⟨lowreq,cross⟩ := trial
      have lower := h.run s hs.1 a b
      have better := good.lower_change lower.change (h.front _ lower.valid)
      dsimp only
      cases out : (q.ask s a b).out with
      | some path =>
        refine ⟨⟨lower.valid,better⟩,.refl _,?_,by simp,?_,by simp⟩
        · intro p hp
          cases hp
          exact ⟨cross,lower.hit _ out⟩
        · have cost := lower.cost
          rw [out] at cost
          simp only [Engine.extend,Option.isSome_some,ite_true] at cost ⊢
          omega
      | none =>
        have decrease := lower.drop out lowreq
        have recCall := ih (q.ask s a b).state ⟨lower.valid,better⟩ (by omega)
        refine ⟨recCall.valid,recCall.change,recCall.hit,recCall.miss,?_,?_⟩
        · have cost := recCall.cost
          simp only [Engine.extend] at cost ⊢
          omega
        · intro no _
          have cost := recCall.drop no req
          simp only [Engine.extend] at cost ⊢
          omega

/-- One more rectangle, with the exact formal semantics over the next field.
The result can be used as the lower comparator for the following rectangle. -/
theorem Verified.extend (h : Verified q v ok chain) (σ : Bit →+* K) (A : Table R J)
    (find : Index R) (law : ∀ s, SearchLaw s (find s)) :
    Verified (q.extend A find) (next σ v A) (Stage q σ v A ok) (Chain A chain) := by
  refine ⟨⟨h.start,Good.fresh σ A (h.front _ h.start)⟩,fun _ hs => hs.2.upper,?_,?_⟩
  · rintro i j ⟨⟨a,b⟩,p⟩ ⟨cross,hp⟩
    exact (next_pair σ v A i j).mpr ⟨a,b,cross,h.sound a b p hp⟩
  · rintro ⟨u,s⟩ hs i j
    by_cases req : u.Request i j
    · simpa only [Engine.extend,req,ite_true] using
        walk_correct h σ A find law i j u req (q.bank s+1) s hs (by omega)
    · simp only [Engine.extend,req,ite_false]
      refine ⟨hs,.refl _,by simp,?_,by simp,?_⟩
      · exact fun _ ind => req (hs.2.upper.request ind)
      · exact fun _ r => (req r).elim

theorem Verified.extendOrdered (h : Verified q v ok chain) (σ : Bit →+* K) (A : Table R J)
    (xs : List R) (covers : ∀ i, i ∈ xs) :
    Verified (q.extend A (ordered xs)) (next σ v A) (Stage q σ v A ok) (Chain A chain) :=
  h.extend σ A (ordered xs) (ordered_law xs covers)

end Correctness

end GMP.Panels
