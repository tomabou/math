import FastLDMI.Tier.Rewrite.Outside

/-! # Local reconstruction gives the cache and scalar balance at the root -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse Replay MM MM.Schur
variable {m k j₀ : ℕ} {e : V ≃ Fin m} {r : Axis V}
  {F : Stream.Jobs V K k} {α : Fin k} {T : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Rect K k m} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {d : j₀ ≤ k}


def replay (e : V ≃ Fin m) (F : Stream.Jobs V K k)
    (v : Reform.Archive K k m) (u : Store V K) : ∀ t : ℕ, t ≤ k → Store V K
  | 0,_ => u
  | t+1,d => splice e F v ⟨t,d⟩ (replay e F v u t (Nat.le_of_succ_le d))

structure Outcome (S : Selection V K) (P : Book V K) (Y : Bin V K) (u : Store V K)
    (M : Polar.Change V K) (o : V → ℤ) : Prop where
  together : S.Together All
  cache : Cache (S.updated o) Y All u M
  balance : (∑ i, o i) = (∑ i, P.offset i) - ∑ i, S.bill i

namespace Live
variable (h : Replay.Run z r e B X T v R)
include h

theorem plays (g : Playback z e T v 0 (Nat.zero_le k) S Y u) (d : j₀ ≤ k) :
    Playback z e T v j₀ d S Y (replay e F v u j₀ d) := by
  induction j₀ with
  | zero => exact g
  | succ j ih =>
    exact advance (α:=⟨j,d⟩) h (ih (Nat.le_of_succ_le d))

theorem sum_value : (∑ i, value z e T v k i) = ∑ i, (z.stage k).q i := by
  exact (e.sum_comp (plan z e T v k)).trans (h.final_price.trans (e.symm.sum_comp (z.stage k).q))

theorem arrayed (g : Playback z e T v k le_rfl S Y u) {u₀ : Store V K}
    (w : z.stage k = beginFrom u₀ Z)
    (p : Fits S All P) (c : Cache P Z All u₀ M) :
    ∃ o, Arrayed S All P u₀.toBed Y u
      (convert (transport z e T v k le_rfl) M S.pick) o := by
  have r := retained_out h g.toMarked c.toSheet (by rw [w]; rfl) S.pick
  apply r.arrayed c.toSheet
  intro i _
  have y := g.restore i P M (p.sub (fun _ _ => trivial))
  have a : cell (beginFrom u₀ Z) i = region All u₀.m (u₀.m i) := by
    ext j; exact (and_iff_right trivial).symm
  have y' := y (by rw [w,a]; exact c.stored i trivial)
  rw [w,a] at y'
  exact y'

theorem conclude (g : Playback z e T v k le_rfl S Y u) {u₀ : Store V K}
    (w : z.stage k = beginFrom u₀ Z) (p : Fits S All P) (c : Cache P Z All u₀ M) :
    ∃ o, Outcome S P Y u (convert (transport z e T v k le_rfl) M S.pick) o := by
  obtain ⟨o,b⟩ := arrayed h g w p c
  refine ⟨o,b.together,b.cache,?_⟩
  have r : Span (All : V → Prop) id := ⟨Function.injective_id,fun _ => trivial,
    fun i _ => ⟨i,rfl⟩⟩
  have y := b.balance r
  have a : (∑ i, u.q i) = ∑ i, u₀.q i := by rw [g.price,sum_value h,w]; rfl
  simp only [tally,id_eq,sum_add_distrib,←mul_sum,a] at y
  omega


end Live

end
end FastLDMI.Tier.Rewrite
