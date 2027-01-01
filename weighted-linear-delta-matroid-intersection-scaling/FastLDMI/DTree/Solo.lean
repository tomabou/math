import FastLDMI.DTree.Switch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

/-! # The exposed singleton terminals stay isolated through every opening -/

def Solo (x : Traverse.State V K) (L : Finset V) :=
  ∀ i ∈ L, ∀ j, x.m j = x.m i → j = i

variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V} {o : W}
    {J : Stream.Jobs V K k} {σ : V ≃ Fin m} {z : Route.Locus policy J}
    {x : Traverse.State V K} {D L : Finset V} {α : Fin k} {t : ℕ}

omit [DecidableEq V] [Fintype V] [Field K] in
theorem Solo.subset {R : Finset V} (p : Solo x L) (u : R ⊆ L) : Solo x R :=
  fun i h => p i (u h)

omit [Fintype V] [Field K] [DecidableEq V] in
theorem Solo.fix (s : Solo x L) (a : ∀ i, x.m (x.m i) = x.m i) (u : i ∈ L) :
    x.m i = i := s i u _ (a i)

theorem terminals (s : Seat A c U p w P u₀.toBed M) (Y : Bin (Axes T I) K) (t : Finset T) :
    Solo (beginFrom u₀ Y) (terms I t) := by
  intro i d j m
  exact s.sheet.isolated trivial (s.singles t i d) trivial m

theorem Solo.bottom (s : Solo (z.stage k) L) : Solo (z.stage 0) L :=
  fun i h j f => s i h j (coarsens z le_rfl j i f)

theorem multiple {y : Traverse.State V K} {b : Traverse.Entry V K} (q : Route.Step policy x b y)
    (same : ∀ j ∈ b.item.scope, j = i) : False := by
  have l := q.scope
  cases q with
  | openAt p =>
    obtain ⟨_,_,_,_,_,a,_⟩ := p.old
    obtain ⟨j,v,n⟩ := a.split
    exact n (congrArg _ ((same _ ((l _).mpr v)).trans (same _ ((l _).mpr a.center)).symm))

theorem Solo.away (s : Solo (z.stage k) L) (α : Fin k) (i : V)
    (u : i ∈ (J α).item.scope) : i ∉ L := by
  intro d
  have y (j : V) (p : j ∈ (J α).item.scope) := s i d j (scope_same z le_rfl α.isLt j i p u)
  exact multiple (z.step α) y

theorem Solo.informs (s : Solo (z.stage k) L) (r : Informs z σ k D) :
    Informs z σ k (D ∪ L) := by
  refine r.transfer ?_
  intro β _ i d
  simp [s.away _ _ d]

theorem Solo.exclude (s : Solo (z.stage k) L) (r : Stamp (z.stage 0) id D) :
    ∀ i ∈ L, i ∉ D := by
  intro i d
  obtain ⟨j,v,k⟩ := r i
  have e := s.bottom i d j v
  have t := s.bottom.fix (z.fixed 0) d
  rw [k i rfl]; simp [pattern,e,t]

theorem Solo.faced (s : Solo (z.stage k) L) (p : Slice (z.stage t) ρ o)
    (i : ρ o ∈ L) (all : ∀ j, j = o) (σ : V ≃ Fin m) (d : t ≤ k) (b : Finset W) :
    Faced z σ d ρ b (graph b 0) := by
  induction t with
  | zero =>
    have u : z.contact.submatrix ρ ρ = 0 := by
      ext i j; rw [all i,all j]; exact z.alt.diag _
    rw [Faced,pulled_zero _ _ _ p.span.inj,u,slide_zero,Matrix.one_mul,amount_zero]
    exact ⟨coord_plane _,coord_layer _ _⟩
  | succ t ih =>
    let α : Fin k := ⟨t,d⟩
    have n : ρ o ≠ (J α).item.hub := fun e =>
      s.away α _ (z.step α).good.hub (e ▸ i)
    exact Faced.skip (α:=α) p n (ih (p.skip (z.step α) n) (Nat.le_of_succ_le d))

end Root

end
end FastLDMI.DTree
