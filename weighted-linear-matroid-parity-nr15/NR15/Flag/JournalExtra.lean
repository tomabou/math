import NR15.Flag.JournalTurn

/-! Scalar semantics. The small circuit can read the current grid
on any exceptional target, even with the ordinary additions delayed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}

theorem exit (u : Permit x n r c mass) (v : j < (probes x).1) :
    turn ((x,e,q),G) ((probes x).2 j) i =
      G ((probes x).2 j) i + extra x e q i ((probes x).2 j) := by
  let z : Turn F := ((x,e,q),G)
  let a := fun l => (passes z l).2 ((probes x).2 j) i
  let f := fun l => part (live x i) (depth x) e (2^l) q
    (fun t => signed e (step x t i ((probes x).2 j)))
  have s : ∀ l < limit x, a l + f l = a (l+1) := by
    intro l _
    change _ = (tick ((x,e,q),(passes z l).1,(passes z l).2)).2 _ _
    rw [rises,increment u (by positivity) v]
  exact (Replay.sum_steps (limit x) s).symm

theorem ignored (v : ∀ j < (probes x).1, i ≠ (probes x).2 j) (u : Census x) :
    turn ((x,e,q),G) i = G i := by
  let z : Turn F := ((x,e,q),G)
  have s (l : ℕ) : (passes z l).2 i = G i := by
    induction l with
    | zero => rfl
    | succ l ih =>
      change (tick ((x,e,q),passes z l)).2 i = _
      rw [tick]
      dsimp only
      split
      · exact (untouched u v).trans ih
      exact ih
  exact s _

def direct (x : Book F) (e : Bool) (q i j : ℕ) : F :=
  if live x i (visit (depth x) e q) then signed e (step x (visit (depth x) e q) i j)
  else 0

theorem aligned (u : q ≤ depth x) (p : Safe (live x i) (depth x) e q) :
    (∑ a ∈ range q, extra x e a i j) = ∑ a ∈ range q, direct x e a i j := by
  unfold extra limit direct
  rw [complete_prefix (fun _ b => b.1) u p]
  rw [← sum_filter,← sum_filter]
  apply sum_bij (fun t _ => visit (depth x) e t)
  · intro t y
    obtain ⟨r,s,v⟩ := mem_filter.mp y
    exact mem_filter.mpr ⟨mem_range.mpr v,by rw [visit_visit (mem_range.mp r)]; exact s⟩
  · intro t y a z v
    exact visit_inj (mem_range.mp (mem_filter.mp y).1) (mem_range.mp (mem_filter.mp z).1) v
  · intro a z
    obtain ⟨r,s⟩ := mem_filter.mp z
    have h := (mem_range.mp r).trans_le u
    exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (visit_lt h),s,by rw [visit_visit h]; exact mem_range.mp r⟩,
      visit_visit h⟩
  intro t y
  rw [visit_visit (mem_range.mp (mem_filter.mp y).1)]

end NR15.Flag.Journal
