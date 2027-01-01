import FastLDMI.Stash.Funds

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Stash
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u v : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {w : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {r : V → Twig V K} {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing
variable {X Y Z : List (Trace V)} {e : Trace V}
open Ridge
variable {j₀ : Fin k} {c : Fin k → ℕ} {m₀ m₁ : ℕ}
open Small
open Motion Stability
variable {d : Motion.Decision V K} {α : ℤ} {μ : V → V}
variable [DecidableEq K] {G : Finset V}
variable {I : Finset V}


/-- Apportion a row panel of size M³ among a coordinates, rounded up. -/
def share (M a : ℕ) := M^3 / a + 1

theorem share_cap (g : a ≤ M^3) : a * share M a ≤ 2*M^3 := by
  rw [share,mul_add,mul_one]
  have := Nat.mul_div_le (M^3) a
  omega

theorem covered (M : ℕ) (g : 0 < a) : M^3 ≤ a * share M a := by
  rw [share,mul_comm,add_mul,one_mul]
  exact (Nat.lt_div_mul_add g).le

def mute (D G : Finset V) := if (G ∩ D).Nonempty then 0 else 1

theorem mute_le (D G : Finset V) : mute D G ≤ 1 := by
  unfold mute; split <;> decide

/-- Accumulated loss of shared path length with the distinguished mark. -/
def splitFee (μ : V → V) (j : V) (C : Finset V) (x y : Store V K)
    (l : ℤ) := ∑ i ∈ C, Armed.dist μ x y l i j

omit [DecidableEq K] in
theorem split_pos (z : Meter.Shift C x y l) (r : j ∈ C) (μ : V → V) :
    0 ≤ splitFee μ j C x y l :=
  sum_nonneg fun _ e => Armed.dist_pos z μ e r

omit [DecidableEq K] in
theorem split_add {u : Store V K} (μ : V → V) (j : V) (C : Finset V)
    (x y : Store V K) (l α : ℤ) :
    splitFee μ j C x u (l+α) = splitFee μ j C x y l + splitFee μ j C y u α := by
  simp_rw [splitFee,Armed.dist_append μ x y u l α,sum_add_distrib]

def Choice (M a : ℕ) (C : Finset V) (x : Store V K) (d : Decision V K)
    (G : Finset V) := Avoid M a C x d G ∧
      (G = ∅ ∨ ∃ h, G = base C x d h ∧ Huge M a C x d h)

local notation "out" => (Grove.clean C P.mate x d 1)

theorem Choice.root (b : Choice M a C x d G) (u : i ∈ G) :
    G = base C x d (rename x d i) ∧ d.mode (rename x d i) = .full := by
  rcases b.2 with rfl|⟨h,rfl,g⟩
  · simp at u
  rw [(mem_part.mp u).2]
  exact ⟨rfl,g.full⟩

theorem Choice.missed (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q α f C d)
    (b : Choice M a C x d G) (r : j ∈ C) (s : j ∈ D) (i : V) (u : i ∈ G) :
    (mute D G : ℤ) ≤ Armed.dist P.mate x out 1 i j := by
  unfold mute
  split
  · exact Armed.dist_pos (Meter.shift_clean z w) _ (mem_univ _) (mem_univ _)
  next h =>
    have q : rename x d i ≠ rename x d j := by
      intro l
      apply h
      refine ⟨j,mem_inter.mpr ⟨?_,s⟩⟩
      rw [(b.root u).1]
      exact mem_part.mpr ⟨r,l.symm⟩
    exact Armed.separated z w (b.1.1 u) q


end
end FastLDMI.Stash
