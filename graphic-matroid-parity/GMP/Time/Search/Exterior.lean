import GMP.Time.Search.Selectors

/-!
# Exterior names and the anchor

Every candidate of a one-hole region is either padding, the anchor
1, or incident to an edge outside the region. In a subregion the
ray to such a name can have an odd interior endpoint only at 1.
We therefore include 1 as a fixed extra candidate. No orientation
or additional incidence query is needed when a region is split.
-/

namespace GMP.Search.Geometry

open GMP.Cost GMP.Shell GMP.Cluster GMP.Queries.Digit GMP.Reduction.ArrayCode

def Exterior (s : Store) (N : ℕ) (R : Region) (x : ℕ) :=
  x = 0 ∨ x = 1 ∨ (Valid (N+1) x ∧ ¬ Interior s N R x)

def Anchor (s : Store) (N : ℕ) (R : Region) (k : ℕ) (t : Names k) :=
  Covers s N R k t ∧ 1 ∈ Tuple.names k t ∧
    ∀ x ∈ Tuple.names k t, Exterior s N R x

variable {s : Store} {N x y k : ℕ} {R A : Region} {t : Names k}

theorem Exterior.sub (h : Exterior s N A x) (sub : ∀ e, Valid N e → R e → A e) :
    Exterior s N R x := by
  rcases h with rfl|rfl|⟨ok,out⟩
  · exact .inl rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr ⟨ok,fun inside => out (fun e he hit => sub e he (inside _ he hit))⟩)

theorem Exterior.tiny (h : Exterior s N R x) : x ≤ N+1 := by
  rcases h with rfl|rfl|⟨ok,_⟩
  · exact Nat.zero_le _
  · omega
  exact ok.2

theorem ray_null (g : Incidence s N) (x : ℕ) : ray s 0 x = 0 := by
  simp [ray,crossing_zero g]

theorem ray_even (g : Incidence s N) (h : Exterior s N R x) (ok : Valid (N+1) y)
    (ne : y ≠ 1) (i : Interior s N R y) :
    odd s (fun e => ray s e x) y = 0 := by
  rcases h with rfl|rfl|⟨hx,out⟩
  · simp [ray_zero,odd]
  · simp [ray,odd,crossing_same]
  have diff : y ≠ x := fun eq => out (eq ▸ i)
  have nz : x ≠ 0 := Nat.ne_of_gt hx.1
  simp only [ray,nz,ite_false,g.path_odd hx (show Valid (N+1) 1 from ⟨le_rfl,by omega⟩) ok,
    flag,diff,ne,zero_add]

theorem Anchor.ray_support [DecidablePred R] (a : Anchor s N R k t) (g : Incidence s N)
    (out : Exterior s N R x) :
    Candidates s N (restrict R (fun e => ray s e x)) k t := by
  refine ⟨a.1.1,?_⟩
  intro y hy oddAt
  by_cases root : y = 1
  · exact root.symm ▸ a.2.1
  apply a.1.2 y hy
  have z := restrict_null R (W := fun e => ray s e x) (ray_null g x)
  constructor
  · by_contra! none
    have zero : odd s (restrict R (fun e => ray s e x)) y = odd s (fun _ => 0) y := by
      apply g.odd_eq hy z
      intro e he touch
      exact ite_eq_right (none e he touch)
    exact oddAt (by simpa [odd] using zero)
  by_contra! inner
  have same : odd s (restrict R (fun e => ray s e x)) y = odd s (fun e => ray s e x) y := by
    apply g.odd_eq hy (z.trans (ray_null g x).symm)
    intro e he touch
    exact ite_eq_left (inner e he touch)
  exact oddAt (same.trans (ray_even g out hy root inner))

end GMP.Search.Geometry
