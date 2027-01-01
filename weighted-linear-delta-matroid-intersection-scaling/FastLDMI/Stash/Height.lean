import FastLDMI.Stash.Release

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


def base (C : Finset V) (x : Store V K) (d : Decision V K) (h : V) :=
  part C (rename x d) h

/-- There is room for at most one such group in the head. -/
structure Huge (M a : ℕ) (C : Finset V) (x : Store V K) (d : Decision V K)
    (h : V) : Prop where
  full : d.mode h = .full
  big : M < (base C x d h).card
  half : a < 2*(base C x d h).card

def Avoid (M a : ℕ) (C : Finset V) (x : Store V K) (d : Decision V K) (G : Finset V) :=
  G ⊆ C ∧ ∀ i ∈ C, i ∉ G → ¬ Huge M a C x d (rename x d i)

omit [DecidableEq K] in
theorem nonempty (g : Huge M a C x d h) : (base C x d h).Nonempty :=
  card_pos.mp ((Nat.zero_le _).trans_lt g.big)

omit [DecidableEq K] in
theorem Huge.only (g : Huge M a C x d h) (r : C.card ≤ a)
    (u : a < 2*(base C x d j).card) : j = h := by
  by_contra v
  have t : Disjoint (base C x d j) (base C x d h) := by
    exact disjoint_left.mpr fun _ b e => v ((mem_part.mp b).2.symm.trans (mem_part.mp e).2)
  have := (card_union_of_disjoint t).symm.le.trans
    (card_le_card (union_subset (smaller ..) (smaller ..)))
  have := g.half
  omega

omit [DecidableEq K] in
theorem Huge.avoid (g : Huge M a C x d h) (r : C.card ≤ a) :
    Avoid M a C x d (base C x d h) := by
  exact ⟨smaller ..,fun _ j v k => v (mem_part.mpr ⟨j,g.only r k.half⟩)⟩

open Meter
theorem no_growth (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q α f C d)
    (g : d.mode (rename x d i) ≠ .full) (j : V) :
    joint (Grove.clean C P.mate x d 1) i j ≤ joint x i j := by
  rw [Grove.clean,joint_trim,Grove.next,release_joint (Grove.Unit.interim z w)]
  change (if rename x d i = rename x d j then Stability.depth i j
    (Grove.node C P.mate x d 1 (rename x d i)) else 0) ≤ _
  split
  next t =>
    have v := z.change w
    have e := (constant v (.inr g) C).1
    have y := v.single (i:=i) (fun a => g ((v.same (v.rename_group i)).trans a)) (v.rename_iff.mp t)
    rw [joint,if_pos y,Grove.node]
    cases a : d.mode (rename x d i) with
    | off => rw [e]
    | pin => rw [e]; exact shorter_le _ _ _ (by decide)
    | full => contradiction
  exact joint_nonneg ..

theorem size_max (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q α f C d) (i : V) :
    size C (Grove.clean C P.mate x d 1) i ≤ (base C x d (rename x d i)).card := by
  apply card_le_card
  intro j l
  obtain ⟨u,g⟩ := mem_filter.mp l
  exact mem_part.mpr ⟨u,Shade.source_eq (Grove.Unit.interim z w) g.symm⟩


end
end FastLDMI.Stash
