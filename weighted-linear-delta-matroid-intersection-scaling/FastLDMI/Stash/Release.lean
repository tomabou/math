import FastLDMI.Stash.Change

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


omit [DecidableEq K] in
theorem released (z : Pending P x L) (C : Finset V) (i : V) (M : ℕ) (D : Finset V) :
    coin M D C x i ≤ coin M D C (release x) i + M^2 := by
  unfold coin
  by_cases t : below x i = none
  · rw [shut z C t]; omega
  cases j : x.nodes (x.m i) with
  | point | pair => exact (t (by rw [Arbor.below,j];rfl)).elim
  | fork l f b a =>
    have e : l = 0 := by by_contra n;exact t (by rw [Arbor.below,j,packet,if_neg n])
    have y : below x i = some (⟨b,a⟩,f) := by rw [Arbor.below,j,packet,if_pos e]
    rw [open_fork z C y,stack,j,visit,List.tail_cons]
    exact debt_lost _

theorem full_closed (z : Arbor.Change P x L d α) (C : Finset V) (μ : V → V)
    (g : d.mode (rename x d i) = .full) :
    below (Grove.layer C μ x d α) i = none := by
  change packet (Grove.node C μ x d α (rename x d i)) = none
  rw [Grove.node,g]
  simp only
  split
  · exact if_neg z.time.positive.ne'
  next v =>
    have o := (constant z (i:=i) (.inl v) C).1
    have y := z.old.stored i trivial
    rw [o] at y
    cases j : x.nodes (rename x d i) with
    | point | pair => rfl
    | fork l f b a =>
      rw [j] at y
      cases y with
      | fork k _ => exact if_neg (add_pos k.positive z.time.positive).ne'

theorem paid_full (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q α f C d)
    (g : d.mode (rename x d i) = .full) (D : Finset V) (M : ℕ) :
    coin M D C x i ≤ coin M D C (Grove.clean C P.mate x d 1) i := by
  refine (lower (z.change w) C P.mate i M D).trans ?_
  rw [coin,coin,Grove.clean,clip,Grove.next,
    shut (Grove.Unit.interim z w) C (full_closed (z.change w) C P.mate g)]

theorem paid_any (z : Scene P C x L) (w : Hunt.Action x.m x.B x.q α f C d)
    (D : Finset V) (i : V) (M : ℕ) :
    coin M D C x i ≤ coin M D C (Grove.clean C P.mate x d 1) i + M^2 := by
  have u := released (Grove.Unit.interim z w) C i M D
  rw [Grove.clean,coin,coin,clip]
  exact (lower (z.change w) C P.mate i M D).trans u


end
end FastLDMI.Stash
