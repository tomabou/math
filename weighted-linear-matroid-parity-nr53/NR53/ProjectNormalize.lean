import NR53.ProjectIdentity

/-! P.23.2 and P.23.3. The normalized columns give a projection onto the true response space. Equality of active coordinates suffices, so this calculation also covers a zero coefficient at the correction source. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {V G : Type} [Fintype V] {C : Family F I V} {S : Hubs C G}
  {g : Guide E}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}
open Wedge
variable {J H' : Type} [Fintype J] {T : Family F I J} {Y : Hubs T H'}
  {x y z : I → F}
namespace Guide
variable (g : Guide E) {b : F}

def normalized (i : I) : I → F := if g.active i then g.vec i else 0

theorem norm_mem (i : I) : g.normalized i ∈ R.W univ D.c := by
  rw [normalized]
  split
  · exact g.member (by assumption)
  · exact Submodule.zero_mem _

theorem at_active (u : g.active j) (i : I) : g.normalized i j = axis F i j := by
  by_cases e : i = j
  · subst i
    rw [normalized,ite_eq_left u,g.lead];simp [axis]
  rw [normalized]
  split
  next h =>
    by_cases v : E.full (R.ofAxis i)
    · have y : j ≠ g.point i := by
        rintro rfl
        have m : g.point (g.point i) = g.point i := g.pin_eq v
        have f : E.full (R.ofAxis (g.point i)) := (E.same (E.atom (g.atPin v))).mp v
        exact (show g.point i ≠ g.point (g.point i) by
          rwa [active,ite_eq_left f] at u) m.symm
      simp [vec,axis,y]
    rw [g.trivial_vec v]
  · simp [axis,Ne.symm e]

theorem determined (h : z ∈ R.W univ D.c) (e : ∀ i, g.active i → z i = 0) : z = 0 := by
  ext i
  by_contra v
  change z i ≠ 0 at v
  have l : ¬g.active i := fun t => v (e i t)
  obtain ⟨_,_,j,_,n,_,u,_⟩ := g.extra h v l
  exact n (e _ u)

theorem normalize_pair (h : axis F i - b • axis F j ∈ R.W univ D.c) :
    axis F i - b • axis F j = g.normalized i - b • g.normalized j := by
  apply sub_eq_zero.mp
  apply g.determined ((R.W univ D.c).sub_mem h
    ((R.W univ D.c).sub_mem (g.norm_mem i) ((R.W univ D.c).smul_mem b (g.norm_mem j))))
  intro k t
  simp [g.at_active t]

/-! P.23.4 at any cut. All insertions up to that cut are included. A former correction source is not discarded merely because its final coefficient has become zero. -/
section
variable {d : I → I → F} {β : I → F} {f : I → I} {A K : Set I}

section

structure Cut (g : Guide E) (d : I → I → F) (β : I → F) (f : I → I)
    (A K : Set I) : Prop where
  sparse : ∀ i ∈ A, d i = axis F i - β i • axis F (f i)
  sound : ∀ i ∈ A, d i ∈ R.W univ D.c
  sources : ∀ i ∈ A, β i ≠ 0 → g.active (f i) → f i ∈ K

namespace Cut
variable {g} (h : g.Cut d β f A K)
include h

end Cut

end

/-! P.23.4. Any fixed inquiry about a prefix remains answerable after deletions and insertions. The first surviving nonzero position is the earlier of the old and insertion answers, with a common sentinel for absence. -/
section
variable {e : (I → F) →ₗ[F] F} {r s : I → ℕ} {N k₀ : ℕ}

def revised (A K : Set I) (r s : I → ℕ) (i : I) :=
  if i ∈ K then s i else if i ∈ A then r i else 0

/-! All insertions can be read off the auxiliary coordinates. A final active location omitted from the old principal names must occur as a correction source. No such extra insertion can come from a locked part. -/
section
variable {L : Posted F I} {M : Table F H I}

def needed (g : Guide E) (L : Posted F I) : Set I :=
  {i | g.active i ∧ ∃ j, L.used j ∧ j ≠ i ∧ L.v j i ≠ 0}

def primary (L : Posted F I) := {i | L.used i}

theorem needed_full (s : Ledger E M L) (l : i ∈ g.needed L) : E.full (R.ofAxis i) := by
  obtain ⟨_,j,u,d,t⟩ := l
  apply s.board.large
  rw [s.inner j u i t]
  by_contra h
  rw [s.narrow j u h] at t
  exact t (by simp [axis,Ne.symm d])

theorem used_by [Fintype H] (s : Sealed E M L) (l : g.active i) :
    ∃ j, L.used j ∧ L.v j i ≠ 0 := by
  by_contra! q
  have b : L.Orth (axis F i) := by
    intro j e
    rw [axis_dot,q j e]
  have e := (R.blocks_iff ..).mp ((s.exact_test _).mpr b) _ (g.member l)
  rw [axis_dot,g.lead] at e
  exact one_ne_zero e

theorem normalized_all [Fintype H] (s : Sealed E M L) (l : g.active i) :
    i ∈ primary L ∪ g.needed L := by
  obtain ⟨j,t,d⟩ := g.used_by s l
  by_cases e : j = i
  · subst j;exact .inl t
  exact .inr ⟨l,j,t,e,d⟩

theorem same_point (s : Ledger E M L) (l : L.used i) (t : L.v i j ≠ 0) :
    g.point i = g.point j :=
  g.group.mpr (s.board.same (s.inner i l j t).symm)

theorem aux_appears (v : L.v i = axis F i - b • axis F j)
    (h : i ≠ j) (p : b ≠ 0) : L.v i j ≠ 0 := by
  simp [v,axis,Ne.symm h,p]

/-! Read each confirmed direction as a basis coordinate with at most one distinct auxiliary coordinate. A visit changing the rooms does not invalidate the entries already confirmed. -/
def Sparse (L : Posted F I) :=
  ∀ i, L.used i → ∃ j : I, ∃ b : F, i ≠ j ∧ L.v i = axis F i - b • axis F j

theorem sparse_nil : Sparse (Posted.nil (F:=F) (I:=I)) :=
  fun _ t => False.elim t

theorem Sparse.lead (t : Sparse L) (a : L.used i) : L.v i i = 1 := by
  obtain ⟨j,b,d,h⟩ := t i a
  simp [h,axis,d]

end

end

end

end Guide

end NR53.Skew.Hubs
