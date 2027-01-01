import FastLDMI.TS2.Compress.Skeleton

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Compress

open Port
open Star (unitVec target)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {B : Matrix V V K} {f y x b : V → K} {p r h i j : V}
    {t d J R : Finset V} {s : Slots V} {w : V → ℕ}

variable {β X : Matrix V V K} {u v : Record V K} {k : V} {D E : Finset V}

def score (w : V → ℕ) (d : Finset V) := ∑ i ∈ d, w i

structure Optimal (s : Slots V) (w : V → ℕ) (B : Matrix V V K) (f : V → K)
    (D : Finset V) (k : V) (u : Record V K) : Prop where
  root : k ∈ D
  indices : u.indices = D.erase k
  sub : ∀ i ∈ u.indices, u.pick i ⊆ D
  valid : ∀ i ∈ u.indices, Distinct s.hub (u.pick i)
  exact : ∀ i ∈ u.indices, ∀ y, s.Success B f (u.pick i) y ↔ y ⬝ᵥ u.vector i ≠ 0
  best : ∀ d ⊆ D, ∀ y, s.Success B f d y →
    ∃ i ∈ u.indices, y ⬝ᵥ u.vector i ≠ 0 ∧ score w d ≤ score w (u.pick i)

theorem Optimal.supp (g : Optimal s w B f D k u) (j) (m : j ∈ u.indices) :
    Supp (spread s.hub (u.pick j)) (u.vector j) := by
  intro i n
  by_contra t
  exact n (testMem (pairProbe.mp ((g.exact j m _).mpr (by simpa [Star.unit_dot] using t))).2)

theorem Optimal.orth (g : Optimal s w B f D k u) (i) (m : i ∈ u.indices) :
    f ⬝ᵥ u.vector i = 0 := by
  by_contra t
  have h := (pairProbe.mp ((g.exact i m f).mpr t)).2
  exact one_ne_zero (h 0 1 (-1) (fun _ _ => rfl) (dotProduct_zero _) (dotProduct_zero _)
    (fun j _ => by simp)).2.1

theorem Optimal.free (g : Optimal s w B f univ k u) (a : s.Total B f) :
    Free u.vector u.indices := by
  obtain ⟨j,n⟩ := Function.ne_iff.mp a.source
  let A : Matrix V V K := Matrix.of fun i => if i = k then unitVec K j else u.vector i
  have e (i) (m : i ∈ u.indices) : A i = u.vector i := by
    change (if i = k then unitVec K j else _) = _
    rw [if_neg (mem_erase.mp (g.indices ▸ m)).1]
  have q : Function.Injective A.mulVec := by
    change Function.Injective A.mulVecLin
    rw [injective_iff_map_eq_zero (f := A.mulVecLin)]
    intro y r
    change A *ᵥ y = 0 at r
    have zero : ∀ d, s.Allowed d → ¬s.Success B f d y := by
      intro d _ l
      obtain ⟨i,m,p,_⟩ := g.best _ (subset_univ _) _ l
      apply p
      rw [dotProduct_comm,←e i m]
      exact congrFun r i
    obtain ⟨c,rfl⟩ := a.spans _ zero
    have z : c * f j = 0 := by
      have t : (unitVec K j) ⬝ᵥ (c • f) = 0 := by
        have b := congrFun r k
        change (if k = k then unitVec K j else u.vector k) ⬝ᵥ (c • f) = 0 at b
        simpa using b
      simpa [Star.unit_dot] using t
    rw [(mul_eq_zero.mp z).resolve_right n,zero_smul]
  intro y
  obtain ⟨r,v⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp q) y
  exact ⟨r,fun i m => by rw [←e i m];exact congrFun v i⟩

end Compress

end
end FastLDMI.TS2
