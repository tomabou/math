import FastLDMI.Drift.Tests

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}


theorem success_distinct (b : s.Success B f d g) : Port.Distinct s.hub d := by
  have u := complete.mpr b
  rw [Complete,Port.pack_probes,Port.packed] at u
  exact u.1

def used (s : Slots V) (B : Matrix V V K) (f g : V → K) (i : V) (l : ℕ) :=
  ∃ d, i ∈ d ∧ s.Allowed d ∧ s.Success B f d g ∧ d.card-1 ≤ l

theorem remove (j : s.hub i = h) (e : s.Allowed d) (b : i ∈ d) :
    d.erase i ⊆ other s h := by
  intro x m
  obtain ⟨k,v⟩ := mem_erase.mp m
  exact outside.mpr fun q => k ((Port.distinct_iff.mp e.2).1 v b (q.trans j.symm))

include w
theorem empty (j : s.hub i = h) :
    ¬low (duplicate s.hub B f g) (other s h) (Even.pair ∅ (top i) (rear i)) l := by
  rintro ⟨u,_,_,m⟩
  rw [paired] at m
  obtain ⟨v,b⟩ := interior _ _ _ _ _ m
  exact insert_ne_empty _ _ (w.strict _ ⟨by rw [w.all];exact subset_univ _,v⟩ b)

theorem used_iff (b : s.hub i = h) :
    low (duplicate s.hub B f g) (other s h) (four ∅ (src V) (prb V) (top i) (rear i)) l ↔
      used s B f g i l := by
  constructor
  · rintro ⟨u,_,e,t⟩
    rw [full] at t
    have v := complete.mp t
    exact ⟨_,mem_insert_self _ _,⟨by rw [w.all];exact subset_univ _,success_distinct v⟩,
      v,by have := card_insert_le i u;omega⟩
  rintro ⟨d,m,y,k,s⟩
  exact ⟨_,remove b y m,by rwa [card_erase_of_mem m],by
    rw [full,insert_erase m];exact complete.mpr k⟩


end
end FastLDMI.Drift
