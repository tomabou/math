import NR53.ProjectNormalize

/-! Ordinal labels for the normalization. Insertion sites precede the first use of the respective coordinate in its group, breaking ties by axis. These labels only specify an order. -/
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
variable {d : I → I → F} {β : I → F} {f : I → I} {A K : Set I}
variable {e : (I → F) →ₗ[F] F} {r s : I → ℕ} {N k₀ : ℕ}
variable {L : Posted F I} {M : Table F H I}

section
variable (L : Posted F I) (r : I → ℕ) (n : ℕ) (id : I → ℕ)

def startRank (i : I) : ℕ :=
  sInf {k | ∃ j, L.used j ∧ g.point j = g.point i ∧ (j = i ∨ L.v j i ≠ 0) ∧ r j = k}

def prior (i : I) := (n+1) * r i + n

def added (i : I) := (n+1) * g.startRank L r i + id i

variable {L r n id}

theorem startRank_le (u : L.used j) (d : g.point j = g.point i)
    (v : j = i ∨ L.v j i ≠ 0) :
    g.startRank L r i ≤ r j :=
  csInf_le (OrderBot.bddBelow _) ⟨j,u,d,v,rfl⟩

theorem added_lt (a : ∀ i, id i < n) (u : L.used j) (d : g.point j = g.point i)
    (v : j = i ∨ L.v j i ≠ 0) :
    g.added L r n id i < prior r n j :=
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (g.startRank_le u d v)) (a _)

theorem prior_lt {n : ℕ} : prior r n i < prior r n j ↔ r i < r j := by
  simp [prior]

theorem added_mod (a : ∀ i, id i < n) : g.added L r n id i % (n+1) = id i := by
  rw [added,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_of_lt (a i))]

theorem prior_mod {n : ℕ} : prior r n i % (n+1) = n := by
  rw [prior,Nat.mul_add_mod,Nat.mod_eq_of_lt (Nat.lt_succ_self _)]

theorem added_ne (a : ∀ i, id i < n) : g.added L r n id i ≠ prior r n j := by
  intro h
  have z := g.added_mod (L:=L) (r:=r) (i:=i) a
  rw [h,prior_mod] at z
  exact (a i).ne z.symm

theorem added_inj (a : ∀ i, id i < n) (h : Function.Injective id) :
    Function.Injective (g.added L r n id) := by
  intro i j e
  apply h
  rw [← g.added_mod (L:=L) (r:=r) (i:=i) a, e,g.added_mod a]

end

/-! Apply the cut lemma at the actual first occurrence of each group. The answer works at every possible bound, including a prefix ending before all insertions have been read. -/
section
variable {n : ℕ} {id : I → ℕ}

def layout (L : Posted F I) (r : I → ℕ) (n : ℕ) (id : I → ℕ) :=
  revised (primary L) (g.needed L) (prior r n) (g.added L r n id)

theorem layout_inj (a : ∀ i, id i < n) (h : Function.Injective id)
    (t : Set.InjOn r (primary L)) :
    Set.InjOn (g.layout L r n id) (primary L ∪ g.needed L) := by
  intro i y j z e
  unfold layout revised at e
  by_cases u : i ∈ g.needed L
  · rw [ite_eq_left u] at e
    by_cases v : j ∈ g.needed L
    · rw [ite_eq_left v] at e
      exact g.added_inj a h e
    · rw [ite_eq_right v,ite_eq_left (z.resolve_right v)] at e
      exact False.elim (g.added_ne a e)
  have u' := y.resolve_right u
  rw [ite_eq_right u,ite_eq_left u'] at e
  by_cases v : j ∈ g.needed L
  · rw [ite_eq_left v] at e
    exact False.elim (g.added_ne a e.symm)
  have v' := z.resolve_right v
  rw [ite_eq_right v,ite_eq_left v'] at e
  exact t u' v' (by simpa [prior] using e)

end

end Guide

end NR53.Skew.Hubs
