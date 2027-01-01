import FastLDMI.Tier.Track.Amortized
import FastLDMI.DTree.Responsive

/-!
# Agreement of the physical plane with the exposed query, at a small leaf

Ordinary pairs are always selected in their entirety. This makes their
internal bases invisible at the physical input of the query.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o b o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}

theorem basis_full (v : IsUnit B.det) :
    Same (graph univ 0) (basis B * graph univ (0 : Matrix V V K)) := by
  apply Same.eq_of_on ((basis_iso v).map (coord_plane _)) (coord_plane _)
  rintro _ ⟨y,rfl⟩
  have q : On (graph univ (0 : Matrix V V K)) _ := ⟨y,rfl⟩
  have d : mom (graph univ (0 : Matrix V V K) *ᵥ y) = 0 :=
    funext fun i => (coord_on.mp q).2 i (mem_univ _)
  rw [← mulVec_mulVec,basis_mv,d,mulVec_zero]
  exact coord_on.mpr ⟨fun i t => (t (mem_univ i)).elim,fun _ _ => rfl⟩

theorem basis_subset (v : IsUnit B.det) (m : D = ∅ ∨ D = univ) :
    Same (graph D 0) (basis B * graph D (0 : Matrix V V K)) := by
  rcases m with rfl|rfl
  · exact (vertical_empty (projects_basis _) (basis_iso v)).symm
  exact basis_full v

theorem size_eq (s : Arbor.Span (fun i => i ∈ D) ρ) :
    D.card = Fintype.card W := by
  rw [← Inventory.size_span s]
  unfold Inventory.size
  congr 1
  ext
  simp

theorem ordinary (t : Stop policy x) (m : x.m h = h)
    (s : Inventory.size (x.part h) < policy.threshold) :
    ¬Rewrite.folded (x.nodes h) := by
  cases v : x.nodes h with
  | point | pair => exact id
  | fork l r b c =>
    exact (t h l r b c ⟨m,v,fun w => (s.not_ge w).elim⟩).elim

theorem whole (a : Rewrite.Choice x D θ) (s : Arbor.Span (x.part h) ρ)
    (m : x.m h = h) {R B : Matrix V V K} (v : x.nodes h = .pair R B) :
    pull ρ D = ∅ ∨ pull ρ D = univ := by
  by_cases f : h ∈ D
  · exact Or.inr (Rewrite.full_pull s (fun i w => (a.leaf _ _ _ m v _ w).mpr f))
  exact Or.inl (Rewrite.empty_pull s (fun i w => mt (a.leaf _ _ _ m v _ w).mp f))

theorem leaf (a : Rewrite.Choice (z.stage 0) D θ)
    (u : z.contact = Route.roots (z.stage 0))
    (s : DTree.Slice (z.stage 0) ρ o) (b : Fintype.card W < policy.threshold)
    (y : Stored E (z.stage 0).bank ((z.stage 0).part (ρ o)) (ρ o)
      (z.stage 0).q N ((z.stage 0).nodes (ρ o))) (e : V ≃ Fin m₀) :
    Same (DTree.pulled z e (Nat.zero_le _) ρ * graph (pull ρ D) 0)
      (block ρ N * graph (pull ρ D) 0) := by
  rw [DTree.pulled_zero _ _ _ s.span.inj]
  have m : (z.stage 0).m (ρ o) = ρ o := s.span.mem o
  have t : z.contact.submatrix ρ ρ = (Route.leaf ((z.stage 0).nodes (ρ o))).submatrix ρ ρ := by
    rw [u]
    exact Matrix.ext fun i j => Route.roots_at (s.span.mem i) (s.span.mem j)
  have n := ordinary z.bottom m (by rw [Inventory.size_span s.span]; exact b)
  rw [t]
  cases v : (z.stage 0).nodes (ρ o) with
  | fork => exact (n (v.symm ▸ trivial)).elim
  | point =>
    rw [v] at y
    cases y with
    | point c g =>
      rw [Rewrite.singleton_map c g s.span,show
        (Route.leaf (.point : Twig V K)).submatrix ρ ρ = 0 from rfl,slide_zero]
  | pair R B =>
    rw [v] at y
    cases y with
    | pair c g =>
      have k := g.unit s.span
      have w : IsUnit (R.submatrix ρ ρ).det := by
        rw [← show _ = R.submatrix ρ ρ from
          Matrix.ext fun i j => g.read _ _ (s.span.mem i) (s.span.mem j)]
        exact k
      rw [Rewrite.pair_map s.span c g,Matrix.mul_assoc]
      exact (basis_subset w (whole a s.span m v)).map _


end
end FastLDMI.Tier.Track
