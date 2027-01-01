import FastLDMI.Tier.Track.Step

/-! # All potentially nonzero fan coefficients on the marked small branches -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v : V → K} {i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K}

open Arbor Traverse Sectional
variable {W : Type} [Fintype W] [DecidableEq W] {ρ : W → V}
    {E G E₀ : Book V K} {N N₀ H₀ L : Polar.Change V K} {Y Z : Bin V K}
    {o o₀ : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {a t m₀ : ℕ} {e : V ≃ Fin m₀} {F : Stream.Jobs V K a}
    {policy : Policy} {z : Route.Locus policy F}
    {α β : Fin a} {d₀ : t ≤ a} {θ : V → V}


variable {C : Finset V} {c : V → Prop} {w : V → ℤ} {m : V → V}
    {u u' : Store V K} {j₀ : Twig V K} {x₀ : Bed V K}


variable {σ : Rewrite.Selection V K}
    {a₀ : Axis V} {T₀ : Finset (Fin m₀)} {X : Stream.Square K m₀ a}
    {v₀ : Reform.Archive K a m₀} {R₀ : Matrix (Fin a) (Fin m₀) K}

def eligible (z : Route.Locus policy F) (D : Finset V) (α : Fin a) :=
  occur D policy.threshold (F α).item.scope (z.stage α).q
    (F α).item.hub (F α).item.len

def replacement (z : Route.Locus policy F) (e : V ≃ Fin m₀) (T₀ : Finset (Fin m₀))
    (v : Reform.Archive K a m₀) (α : Fin a) :=
  occur (pull e T₀) policy.threshold (F α).item.scope (Rewrite.value z e T₀ v α)
    (Rewrite.center e v α) (F α).item.len

def allowance (z : Route.Locus policy F) (D : Finset V) :=
  4 * Fintype.card V + 10 * (D.card * policy.threshold)

theorem Trust.totals (h : Trust z e (pull e T₀) σ θ Y)
    (r : Replay.Run z a₀ e B X T₀ v₀ R₀)
    (g : Rewrite.Playback z e T₀ v₀ 0 (Nat.zero_le _) σ Y u) :
    (∑ α, eligible z (pull e T₀) α) ≤ allowance z (pull e T₀) ∧
    (∑ α, replacement z e T₀ v₀ α) ≤ allowance z (pull e T₀) := by
  let ms (s : ℕ) := if d : s ≤ a then (Rewrite.replay e F v₀ u s d).m else id
  have step (α : Fin a) := Rewrite.Live.plays r g α.isLt.le
  constructor
  · exact spent (D:=pull e T₀) (w:=σ.book.pay) (M:=policy.threshold)
      (ms:=fun i => (z.stage i).m) (qs:=fun i => (z.stage i).q)
      (S:=fun i => (F i).item.scope) (a:=fun i => (F i).item.hub)
      (t:=fun i => (F i).item.len) (fun i => h.old r (step i))
  apply spent (D:=pull e T₀) (w:=flipPrice σ.book.pay σ.pick) (M:=policy.threshold)
    (ms:=ms) (qs:=Rewrite.value z e T₀ v₀)
    (S:=fun i => (F i).item.scope) (a:=Rewrite.center e v₀)
    (t:=fun i => (F i).item.len)
  intro i
  have k := h.fresh r (step i)
  have p := Rewrite.Live.advance (α:=i) r (step i)
  rw [(step i).price,p.price] at k
  simp only [ms,dif_pos i.isLt.le,dif_pos i.isLt]
  rw [dif_pos (show i.val+1 ≤ a from i.isLt)]
  exact k

variable [DecidableEq K]

theorem charged (r : Replay.Run z a₀ e u.B X T₀ v₀ R₀)
    (w : DTree.Informs z e a (pull e T₀))
    (n : z.contact = Route.roots (z.stage 0)) (q : Rewrite.Choice (z.stage 0) (pull e T₀) θ)
    (p : Rewrite.Unmarked G (z.stage 0)) (l : z.stage a = beginFrom u Z)
    (j : Rewrite.Fits (Rewrite.selection G (z.stage 0) (pull e T₀)) All E)
    (t : Cache E Z All u N) :
    (∑ α, eligible z (pull e T₀) α) ≤ allowance z (pull e T₀) ∧
    (∑ α, replacement z e T₀ v₀ α) ≤ allowance z (pull e T₀) := by
  have h : Trust z e (pull e T₀) (Rewrite.selection G (z.stage 0) (pull e T₀)) θ
      (Rewrite.bin a₀ (z.stage 0) θ (Rewrite.incoming e v₀)) := by
    refine ⟨w,n,q,rfl,?_,fun _ m => m.clear q _ _⟩
    rw [l]
    exact Available.root j t
  exact h.totals r (Rewrite.Live.start r n q p)


end
end FastLDMI.Tier.Track
