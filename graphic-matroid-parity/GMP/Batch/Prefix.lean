import UMP.RootStackPhase

/-!
# A capped stack sweep

The finite device of Matoya's UMP implementation normally consumes every
central query. Here the next successful path also consumes one unit of
capacity. The program returns immediately when the capacity is exhausted.
No extra path is queried or committed. Every emitted pivot is part of the
original sweep, and every underfilled execution agrees with it in full.
-/

namespace GMP.Batch

open UMP.Root.UnitStep.Stack

variable {R S T M : Type} [DecidableEq R]

/-- A query about an inactive pair still advances the input cursor. -/
def capped (d : Device R S T M) :
    List (R × R) → ℕ → M → Engine R S T → Registry R S → Run R S T M
  | [], _, m, _, s => ⟨m,s,[],0⟩
  | _::_, 0, m, _, s => ⟨m,s,[],0⟩
  | (i,j) :: qs, k+1, m, q, s =>
    let b := openPair q i j s
    match b.out with
    | none =>
      let u := capped d qs (k+1) m q b.state
      {u with visits := b.visits + u.visits}
    | some t =>
      let n := d.commit m i j t
      let u := capped d qs k n (d.snap n) b.state
      {u with pivots := ((i,j),t) :: u.pivots, visits := b.visits + u.visits}

omit [DecidableEq R] in
structure Prefix (d : Device R S T M) (k : ℕ) (m : M) (u v : Run R S T M) : Prop where
  paths : u.pivots <+: v.pivots
  limit : u.pivots.length ≤ k
  visits : u.visits ≤ v.visits
  endAt : u.pivots.length < k → u = v
  legal : ∀ {chain : M → R → R → T → Prop},
    Steps d chain m v.pivots v.table → Steps d chain m u.pivots u.table

theorem capped_spec (d : Device R S T M) (qs : List (R × R)) (k : ℕ)
    (m : M) (q : Engine R S T) (s : Registry R S) :
    Prefix d k m (capped d qs k m q s) (sweep d qs m q s) := by
  induction qs generalizing k m q s with
  | nil =>
    exact ⟨List.prefix_rfl, Nat.zero_le _, le_rfl, fun _ => rfl, fun h => h⟩
  | cons p qs ih =>
    obtain ⟨i,j⟩ := p
    cases k with
    | zero =>
      exact ⟨List.nil_prefix, le_rfl, Nat.zero_le _, by simp [capped], fun _ => .done _⟩
    | succ k =>
      rw [capped,sweep]
      dsimp only
      cases he : (openPair q i j s).out with
      | none =>
        have h := ih (k+1) m q (openPair q i j s).state
        refine ⟨h.paths,h.limit,Nat.add_le_add_left h.visits _,?_,h.legal⟩
        intro lt
        dsimp only
        rw [h.endAt lt]
      | some t =>
        let n := d.commit m i j t
        have h := ih k n (d.snap n) (openPair q i j s).state
        refine ⟨List.cons_prefix_cons.mpr ⟨rfl,h.paths⟩, Nat.succ_le_succ h.limit,
          Nat.add_le_add_left h.visits _,?_,?_⟩
        · intro lt
          dsimp only
          rw [h.endAt (Nat.lt_of_succ_lt_succ lt)]
        · intro chain hs
          cases hs with
          | more yes later => exact .more yes (h.legal later)

/-- Entry to the capped numerical stack with fresh state and colors. -/
def begin (d : Device R S T M) (qs : List (R × R)) (k : ℕ) (m : M) :=
  capped d qs k m (d.snap m) (id,d.init)

theorem begin_spec (d : Device R S T M) (qs : List (R × R)) (k : ℕ) (m : M) :
    Prefix d k m (begin d qs k m) (phase d qs m) :=
  capped_spec d qs k m _ _

end GMP.Batch
