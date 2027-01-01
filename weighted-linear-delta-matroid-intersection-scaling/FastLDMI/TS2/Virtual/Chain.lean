import FastLDMI.TS2.Gauge.Detect

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Virtual

open Gliding Scan Polar.Port
open Star (unitVec unit_dot dot_unit)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {E : Scan.Data V K} {R : Trace V} {i j k h : V}
    {S T : Finset V} {u f g x : V → K} {a b : K}

/-- A branch of the ordered trace, ending at i. -/
structure Chain (R : Trace V) (S : Finset V) (i : V) : Prop where
  alive : ∀ j ∈ S, R.on j
  tip : i ∈ S
  latest : ∀ j ∈ S, R.stamp j ≤ R.stamp i
  via : ∀ j ∈ S, ∀ k, R.via j = some k → k ∈ S
  covers : ∀ j ∈ S, j ≠ i → ∃ k ∈ S, R.via k = some j
  order : ∀ j ∈ S, ∀ k ∈ S, R.stamp j < R.stamp k → R.stamp j ≤ R.rank (R.via k)

theorem chain (a : R.Ordered E) (p : R.on i) : ∃ S, Chain R S i := by
  suffices e : ∀ n j, R.on j → R.stamp j < n → ∃ S, Chain R S j from
    e _ i p (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro i _ h;omega
  | succ n ih =>
    intro j v g
    have w := a.earlier j v j v rfl
    cases b : R.via j with
    | none =>
      exact ⟨{j},by constructor <;> simp [v,b]⟩
    | some k =>
      have live := (a.links j v).1
      rw [b,Trace.rank] at live w
      obtain ⟨S,c⟩ := ih k live (by omega)
      have l (m : V) (t : m ∈ S) : R.stamp m < R.stamp j := (c.latest _ t).trans_lt w
      refine ⟨insert j S,?_,mem_insert_self ..,?_,?_,?_,?_⟩
      · intro m t
        rcases mem_insert.mp t with rfl|z
        · exact v
        exact c.alive _ z
      · intro m t
        rcases mem_insert.mp t with rfl|z
        · exact le_rfl
        exact (l _ z).le
      · intro m t o q
        apply mem_insert_of_mem
        rcases mem_insert.mp t with rfl|z
        · rw [b] at q
          exact (Option.some.inj q) ▸ c.tip
        exact c.via _ z _ q
      · intro m t n
        have y := (mem_insert.mp t).resolve_left n
        by_cases h : m = k
        · exact ⟨j,mem_insert_self ..,h.symm ▸ b⟩
        obtain ⟨r,s,q⟩ := c.covers _ y h
        exact ⟨r,mem_insert_of_mem s,q⟩
      intro m t o r d
      rcases mem_insert.mp r with rfl|z
      · rw [b,Trace.rank]
        exact c.latest _ ((mem_insert.mp t).resolve_left (by rintro rfl;omega))
      rcases mem_insert.mp t with rfl|y
      · exact ((l _ z).not_ge d.le).elim
      exact c.order _ y _ z d

end Virtual

end
end FastLDMI.TS2
