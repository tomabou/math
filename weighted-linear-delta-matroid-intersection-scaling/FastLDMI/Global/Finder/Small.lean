import FastLDMI.Global.Finder.Seed

/-! # Full responses in one or two physical coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
    {k : V} {g : V → G} {h : Heads g} {C : Change V K}
    {S : Table V K} {W : Finset V → Prop} {D : Finset V}
    {r f : V → K} {l : ℤ} {B : Matrix V V K}
    {a : Arms.Allowed g} {R : Table.Tables g K}
    {L : G → Type} {P : Rep V K}


variable {i : V} {v : Arms.Point k K}

theorem Firm.detect (u : Firm k S) (n : i ≠ k) (a : W univ)
    (full : ∀ d, S.legal d → d ≠ ∅ → d = univ) :
    ∃ v, proposal k S W univ v := by
  have z : Star.unitVec K i ≠ 0 := by
    intro bad
    have y : (1 : K) = 0 := by
      simpa [Star.delta] using congrFun bad i
    exact one_ne_zero y
  obtain ⟨P,⟨d,j,e⟩,t⟩ := u.full.tests _ z
  obtain ⟨w,b⟩ := u.full.lines P ⟨d,j,e⟩
  have ne : d ≠ ∅ := by
    rintro rfl
    have g := (Layer.unique e u.empty).tests k (Star.unitVec K i)
    have r := (vertical_ray K k).tests.mp (g.mp t)
    rw [Star.dot_unit,Star.delta,if_neg n] at r
    contradiction
  have same := full d j ne
  rw [same] at j e
  exact ⟨⟨P,w,e.plane,b⟩,a,j,e⟩

theorem Firm.single_read (u : Firm k S) (a : proposal k S W D v) (n : D ≠ ∅)
    (z : ∀ j, j = i ∨ j = k) : v.reads r ↔ r i ≠ 0 := by
  have e (j : V) (d : j ≠ i) : v.vec j = 0 := by rw [(z j).resolve_left d]; exact u.hub a n
  have t : v.vec i ≠ 0 := by
    intro b
    exact v.ray.ne (funext fun j => by
      by_cases q : j = i
      · rw [q,b]; rfl
      exact e j q)
  rw [Arms.Point.reads,dotProduct,sum_eq_single i]
  · exact ⟨fun h x => h (by rw [x,zero_mul]),fun h => mul_ne_zero h t⟩
  · exact fun j _ d => mul_eq_zero_of_right _ (e j d)
  simp

theorem Firm.two (u : Firm k S) (a : W ∅) (b : W univ)
    (full : ∀ d, S.legal d → d ≠ ∅ → d = univ)
    (pair : ∀ i, i ≠ k → ∀ j, j = i ∨ j = k) :
    (seed_board K k false).exact S W := by
  let p := seed_board K k false
  have inside (i : V) : i ∈ (seed K k false).indices := mem_univ _
  have m (j : ↥(seed K k false).indices) (n : j.val ≠ k) : p.flag.support j = univ := if_neg n
  have blank (j : ↥(seed K k false).indices) (n : j.val = k) : p.flag.support j = ∅ := (p.empty _ j.property).mpr n
  have v (j : ↥(seed K k false).indices) (x : Arms.Point k K)
      (a : proposal k S W (p.flag.support j) x) (r : V → K) : x.reads r ↔ r j.val ≠ 0 := by
    by_cases z : j.val = k
    · rw [blank j z] at a
      rw [z]; exact u.empty_read a
    exact u.single_read a (fun t => z ((p.empty _ j.property).mp t)) (pair _ z)
  constructor
  · intro j
    by_cases n : j.val = k
    · rw [blank j n]
      exact ⟨_,u.vacuum a⟩
    rw [m j n]
    exact u.detect n b full
  · intro d x h r t
    obtain ⟨i,y⟩ : ∃ i, r i ≠ 0 := by
      by_contra! q
      exact t (by rw [show r = 0 from funext q, zero_dotProduct])
    exact ⟨⟨i,inside _⟩,(seed_read p _ _).mpr y⟩
  · intro j x xj r _
    exact (v j x xj r).trans (seed_read p j r).symm
  intro j d x sub dx r y
  have ne : d ≠ ∅ := fun e => sub.2 (by rw [e]; exact empty_subset _)
  have z : j.val = k := by
    by_contra n
    exact sub.2 (by rw [m j n]; exact subset_univ _)
  have q : ∃ i, i ≠ k := by
    by_contra! t
    exact x.ray.ne (funext fun i => by rw [t i,u.hub dx ne]; rfl)
  obtain ⟨i,t⟩ := q
  refine ⟨⟨i,inside _⟩,?_,(seed_read p _ _).mpr ((u.single_read dx ne (pair _ t)).mp y)⟩
  change (if j.val = k then 0 else 1 : ℕ) < (if i = k then 0 else 1 : ℕ)
  rw [if_pos z,if_neg t]
  decide

end
end FastLDMI.Global.Finder
