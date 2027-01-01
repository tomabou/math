import FastLDMI.Brook.Run

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Brook
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise Current
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}


variable {S : V → Answer V K} {Y₂ : V → Matrix V V K}

theorem repair (a₀ : Leap.Origin e C P Q x₀ h g₀ B x L f)
    (b₀ : Branch P (inside C) h q A l g₀ x₀.toBed B)
    (r : Pass Q C x L (x₀.q h) f l y N f') :
    Repaired e (inside C) P Q (crown h q l g₀ x₀) y A N := by
  have d := a₀.start b₀
  rw [d.price] at r
  have g := (Pass.climbing d.reached a₀.cover a₀.signal b₀.positive.le r).1
  exact Climbing.finish a₀.amend a₀.cover b₀ a₀.old g (zero_add _)

def answer (y : Store V K) (A : Matrix V V K) : Answer V K := ⟨y,A,.quiet⟩

theorem solves (w₀ : Children (Fintype.card V + 1) P Q C x B S Y₂)
    (b₀ : Branch P (inside C) h q A l f x.toBed B)
    (r₀ : Segment M R a D E C Q j (Small.start C x S) (diagonal C (blockMap x.m Y₂))
      (x.q h) (trial C x.m S f) l y N f' l₀)
    (m₀ : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
      L.submatrix e e = (Small.initial C x.m S h f).submatrix e e) :
    Solved (Fintype.card V+1) P Q C h q A (.fork l f x.toBed x.nodes)
      (answer y (L*applyAll l₀)) N := by
  refine ⟨r₀.pass.scene.trim,r₀.normal,?_,?_⟩
  · intro U _ _ e s
    exact (repair (w₀.entrance s b₀.ordinary h f) b₀ r₀.pass).above
  intro U _ _ e s
  change (L*applyAll l₀).submatrix e e = _
  rw [r₀.turn.1.1.right s,m₀ s,w₀.initial_sub s b₀,r₀.turn.2 s,
    bridge_comp ((w₀.entrance s b₀.ordinary h f).scene.trim.unit s)]

theorem on_entry (w₀ : Children (Fintype.card V + 1) P Q C x B S Y₂)
    (b₀ : Branch P (inside C) h q A l f x.toBed B)
    (o : Ready M R a D E C j) (s₀ : v.len ≤ M^2) :
    let p := run v C h Q.mate l (Small.start C x S) (x.q h) (trial C x.m S f)
    (∃ N g, Segment M R a D E C Q j (Small.start C x S) (diagonal C (blockMap x.m Y₂))
      (x.q h) (trial C x.m S f) l p.val.1 N g p.val.2) ∧
      (p.time:ℤ) ≤ 16+83000*Meter.cost M (M^2) R C (Small.start C x S) p.val.1 l := by
  have d := w₀.entrance (Span.subtype (inside C)) b₀.ordinary h f
  exact run_ok d.scene (d.beam b₀) w₀.clip_start o s₀ h b₀.positive.le


end
end FastLDMI.Brook
