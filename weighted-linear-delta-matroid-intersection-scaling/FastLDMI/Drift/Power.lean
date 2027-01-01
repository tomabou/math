import FastLDMI.Drift.Law

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Drift
open Star Polar Global.Finder Even
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {s : Slots V} {h i j k p y : V} {f g z x r : V → K} {B : Matrix V V K}
    {q : V → ℤ} {a : ℤ} {d u : Finset V} {l m n : ℕ}
    {w : Heavy.Problem s B f h q a}


theorem direct (b : s.Success B f d (unitVec K i)) (a : Alt B)
    (y : s.hub i ≠ i) (k : ∀ j, s.hub (s.hub j) = s.hub j) :
    i ∈ d := by
  obtain ⟨j,m,v⟩ := (complete.mpr b).row (duplicate_alt _ a _ _)
    (x:=prb V) (by simp [prb])
  rcases j with _|u|u
  · exact (v rfl).elim
  · have e : i ≠ s.hub u := fun d => y (by rw [d,k])
    change unitVec K i (s.hub u) ≠ 0 at v
    simp [e] at v
  · change unitVec K i u ≠ 0 at v
    have x : i = u := by by_contra z;simp [z] at v
    exact x.symm ▸ (show u ∈ d from by simpa using m)

theorem noG (s : Slots V) (B : Matrix V V K) (e : Alt B) (h : V) (l : ℕ) :
    ¬G s B h 0 l := by
  rintro ⟨d,_,_,g⟩
  obtain ⟨j,m,v⟩ := g.row (duplicate_alt _ e _ _) (x:=prb V) (by simp [Even.pair])
  rcases j with i|i <;> exact v rfl

include w in
theorem exists_F (i : V) (e : s.hub i = h) (g : i ≠ h) (k : f p ≠ 0) (z : i ≠ p) :
    ∃ l, F s B h f l := by
  have a : ¬∃ c : K, unitVec K i = c • f := by
    rintro ⟨c,r⟩
    have d := congrFun r p
    rw [delta,if_neg z,Pi.smul_apply,smul_eq_mul,eq_comm] at d
    have s := (mul_eq_zero.mp d).resolve_right k
    simpa [s] using congrFun r i
  obtain ⟨d,u,v⟩ := w.toTotal.detect a
  have m := direct v w.alt (e.trans_ne g.symm) w.fixed
  have t := (law (w:=w) e (unitVec K i) (d.card-1)).left ⟨_,m,u,v,le_rfl⟩
  rcases t with ⟨l,_,_,y,_⟩|⟨_,l,_,_,y⟩
  · exact ⟨_,y⟩
  have p₁ : unitVec K i h = 0 := by simp [g]
  have p₂ (j) (n : j ∈ other s h) : unitVec K i j = 0 := by
    rw [delta,if_neg (fun t => outside.mp n (by rw [←t,e]))]
  exact (noG s B w.alt h l ((shift w.fixed w.heavy p₁ p₂).mp y)).elim


end
end FastLDMI.Drift
