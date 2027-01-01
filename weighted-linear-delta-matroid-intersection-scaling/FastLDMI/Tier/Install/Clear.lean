import FastLDMI.Tier.Install.Advance

/-! # The directory is reusable for the entire next window -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Pulse Rewrite Traverse Sectional MM MM.Schur
noncomputable section
variable {V I K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k : ℕ} {r : Axis V} {e : V ≃ Fin m} {i j h : V}
  {M B J L : Matrix V V K} {P : Book V K} {U : Store V K}
  {x : Traverse.State V K} {D : Finset V} {T : Finset (Fin m)} {θ : V → V}
  {F : Stream.Jobs V K k} {v : Reform.Archive K k m} {α : Fin k}
  {Y : Bin V K} {b : Bed V K} {c : V → Twig V K}

variable {P₀ : Book V K} {O : Polar.Change V K} {l t : ℤ}
  {policy : Policy} {z : Route.Locus policy F} {X : Stream.Square K m k}
  {a b₀ : ℕ} {R : Rect K k m} {u u₀ : Store V K}
  {j₀ : ℕ} {d : j₀ ≤ k} {y : Traverse.State V K} {w : Traverse.Entry V K}
  {s : V → K}


variable [DecidableEq K]

theorem lifted (y : Replay.Run z r e B X T v R) (g : Marked z e T v 0 u)
    (h : Bottom z Y) (l : Horizon z Y t 0 u) (s : ℕ) (d : s ≤ k) :
    Marked z e T v s (replay e F v u s d) ∧
    Horizon z Y t s (replay e F v u s d) := by
  induction s with
  | zero => exact ⟨g,l⟩
  | succ s ih =>
    obtain ⟨a,b⟩ := ih (Nat.le_of_succ_le d)
    exact ⟨Live.marked (α:=⟨s,d⟩) y a,up (α:=⟨s,d⟩) y a h b⟩

theorem carry (y : Replay.Run z r e B X T v R) (a : Choice (z.stage 0) (pull e T) θ)
    (l : Rewrite.Large (z.stage 0) policy.threshold)
    (o : policy.within t) (g : z.stage k = beginFrom u₀ Y)
    (f : V → V) :
    let u := rebuild r f (z.stage 0) e F v (pull e T) θ
    Marked z e T v k u ∧ Clear (bin r (z.stage 0) θ (incoming e v)) All u t := by
  obtain ⟨_,_,w⟩ := z.valid 0
  have h : Bottom z (bin r (z.stage 0) θ (incoming e v)) :=
    indexed a r w l _
  have m : Marked z e T v 0 (launch r f (z.stage 0) e v (pull e T) θ) :=
    ⟨fun i => a.within _ (z.fixed 0 i),fun _ _ e => congrArg θ e,
      (start_price ..).symm,rfl⟩
  obtain ⟨c,b⟩ := lifted y m h (horizon r a (reserve z.bottom l o) e v f) k le_rfl
  refine ⟨c,fun i _ => ?_⟩
  have p := b i
  have E : region All (rebuild r f (z.stage 0) e F v (pull e T) θ).m
      ((rebuild r f (z.stage 0) e F v (pull e T) θ).m i) = Rewrite.cell (z.stage k) i := by
    ext j
    exact (and_iff_right trivial).trans c.iff
  rw [E]
  have d : (z.stage k).depth i = 0 := by rw [g]; rfl
  rw [d,sub_zero] at p
  exact p


end
end FastLDMI.Tier.Install
