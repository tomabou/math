import FastLDMI.Tier.Track.Pair

/-! # The two prices visible on an exact nonempty response -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

theorem pair_cost (x : T.Exact J P) (d : i ≠ h) (w : Shows P (pattern i h)) :
    T.q h + T.q i = T.fee J := by
  have b := ((Polar.Layer.test x _).mp w).2
  rw [score_eq,Polar.Table.cap,pattern_eq d,cost,sum_pair d] at b
  omega

theorem prices (b : T.Good h) (j : T.legal J) (x : T.Exact J P)
    (a : On P u) (n : pos u i ≠ 0) : i = h ∨ T.q i = T.fee J - T.q h := by
  by_cases k : i = h
  · exact Or.inl k
  obtain ⟨v,z⟩ := b.full.lines _ ⟨_,j,x⟩
  have e := pair_cost x k (pattern_show x.plane z (arm_at z a n k))
  exact Or.inr (by omega)

theorem Active.bottom (w : Active (T.rise h l) J) (b : T.Ordinary) (j : T.legal J)
    (d : 0 < l) : ∃ R u, T.Exact J R ∧ On R u ∧ pos u h ≠ 0 := by
  obtain ⟨P,x,p⟩ := w
  obtain ⟨R,v,t,e,_⟩ := b.down j d x
  obtain ⟨i,y,n⟩ := p.arm x.plane e
  have s := (Polar.Layer.test x _).mp (pattern_show x.plane e n)
  have q := (T.rise_exact h l J P).mp x
  have z := ((Polar.Layer.test q _).mp (pattern_show x.plane e n)).2
  have a := ((achieves_grow (b.bound J j) (b.even j) d s.1).mp z).1
  have k := (Polar.Layer.test t _).mpr ⟨s.1,a⟩
  obtain ⟨u,f,m⟩ := shows_nonzero (i:=h) k (by simp [pattern_eq y])
  exact ⟨_,_,t,f,m⟩

theorem Active.reversed (w : Active S D) (g : Polar.Table.Relation T S D A)
    (u : Preserves T.q S.q A) (a : S.legal ∅) (b : T.legal ∅)
    (x : S.Exact ∅ (graph ∅ 0)) (y : T.Exact ∅ (graph ∅ 0)) :
    Active T D := by
  have p := g.exact u a x
  have e₀ : (∅:Finset V) ∆ D = D := by ext; simp [mem_symmDiff]
  rw [e₀] at p
  refine ⟨_,p,?_⟩
  intro eq
  have m := g.inv u.toIso
  have d := m.exact u.inv b y
  rw [e₀] at d
  obtain ⟨P,e,v⟩ := w
  have t : T.legal D := by rw [← e₀]; exact (g.inputs _).mpr a
  have n := m.exact u.inv t (p.change eq)
  rw [show D ∆ D = (∅:Finset V) by ext; simp [mem_symmDiff]] at n
  exact v ((Polar.Layer.unique e d).trans (Polar.Layer.unique n x))


end
end FastLDMI.Tier.Track
