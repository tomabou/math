import FastLDMI.Tier.Rewrite.Done
import FastLDMI.Tier.Rewrite.Leaf

/-! # The bottom principal blocks have the exact post-pivot self contacts -/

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


def incoming (e : V ≃ Fin m) (v : Reform.Archive K k m) :=
  v.log.contacts.submatrix e e

theorem start_price (z : Route.Locus policy F) (e : V ≃ Fin m) (T : Finset (Fin m))
    (v : Reform.Archive K k m) :
    value z e T v 0 = flipPrice (z.stage 0).q (pull e T) := by
  ext i
  change flipPrice ((z.stage 0).q ∘ e.symm) T (e i) = _
  simp [flipPrice]

theorem price_sub (q : V → ℤ) (D : Finset V) (a : U → V) :
    flipPrice q D ∘ a = flipPrice (q ∘ a) (pull a D) := by
  ext i; simp [flipPrice]

theorem price_at (z : Route.Locus policy F) (e : V ≃ Fin m) (t : ℕ) (a : U → V) :
    z.prices e t ∘ (e ∘ a) = (z.stage t).q ∘ a := by
  ext i
  change (z.stage t).q (e.symm (e (a i))) = _
  simp

namespace Live
variable (h : Replay.Run z r e B X T v R)
include h


/-- Cross-branch entries need not be the initial post-pivot entries.
Every pair is measured on the same alternating matrix in either order. -/
theorem incoming_alt : Alt (incoming e v) := by
  have n := Adapt.ordered_iff.mp (Reform.nested z.ordered e)
  have a := h.correct.first.serial
  have q := h.correct.steps.local (Reform.nested z.ordered e) (Reform.support h.answers)
    (Reform.zones e F)
  constructor
  · intro i
    obtain ⟨u,g⟩ := n.exists (e i) (e i)
    change v.log.contacts (e i) (e i) = 0
    rw [h.correct.first.get q g]
    exact (a.alt (alt_neg h.pivot.alt) u g.1).diag _
  intro i j
  obtain ⟨u,g⟩ := n.exists (e i) (e j)
  have p : Sweep.Starts (Reform.zones e F) (e j) (e i) u :=
    ⟨g.1,fun α => ⟨fun d w => (g.2 α).1 d w.symm,fun d => ((g.2 α).2 d).symm⟩⟩
  change v.log.contacts (e i) (e j) = -v.log.contacts (e j) (e i)
  rw [h.correct.first.get q g,h.correct.first.get q p]
  exact (a.alt (alt_neg h.pivot.alt) u g.1).skew _ _

theorem incoming_on (s : Span (cell (z.stage 0) i) a) :
    (incoming e v).submatrix a a = (-v.matrix).submatrix (e ∘ a) (e ∘ a) := by
  ext b c
  have u : z.group e 0 (e (a b)) = z.group e 0 (e (a c)) := by
    change (z.stage 0).m (e.symm (e (a b))) = (z.stage 0).m (e.symm (e (a c)))
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact (show (z.stage 0).m _ = _ from s.mem b).trans
      (show (z.stage 0).m _ = _ from s.mem c).symm
  have x : Sweep.Starts (Reform.zones e F) (e (a b)) (e (a c)) 0 := by
    refine ⟨Nat.zero_le _,fun α => ⟨fun d => (Nat.not_lt_zero _ d).elim,?_⟩⟩
    intro d
    rw [Reform.zone_at,Reform.zone_at]
    exact z.closed u d
  exact (h.correct.get h.pivot.alt z.ordered h.answers x).trans
    (by rw [Reform.contact_zero]; rfl)

theorem first_map (s : Span (cell (z.stage 0) i) a) :
    block a (transport z e T v 0 (Nat.zero_le _)) =
      slide ((incoming e v).submatrix a a) * turn K (pull a (pull e T)) *
        slide (-(z.contact.submatrix a a)) := by
  have p := via (z:=z) e 0 (Nat.zero_le _) _ (Closed.level _ i)
  rw [transport,block_block,h.on_leaf p (encode s e) (fun _ _ x y =>
    (show (z.stage 0).m _ = _ from x).trans (show (z.stage 0).m _ = _ from y).symm)]
  have w : (-z.stored e).submatrix (e ∘ a) (e ∘ a) = -(z.contact.submatrix a a) := by
    ext; simp [Route.Locus.stored,Stream.root]
  have t : pull (e ∘ a) T = pull a (pull e T) := by ext; simp
  rw [w,t,incoming_on h s]

theorem legal (i : V) :
    LegalContact (cell (z.stage 0) i) (value z e T v 0) (incoming e v) := by
  intro U _ _ a s
  refine ⟨⟨fun _ => (incoming_alt h).diag _,fun _ _ => (incoming_alt h).skew _ _⟩,?_⟩
  have p := via (z:=z) e 0 (Nat.zero_le _) _ (Closed.level _ i)
  have q := h.on_group (Nat.zero_le _) p (encode s e)
  rw [price_at,←block_block] at q
  change Preserves (value z e T v 0 ∘ a) ((z.stage 0).q ∘ a)
    (block a (transport z e T v 0 (Nat.zero_le _))) at q
  rw [first_map h s,Matrix.mul_assoc] at q
  have f : Preserves ((z.stage 0).q ∘ a) ((z.stage 0).q ∘ a)
      (slide (z.contact.submatrix a a)) := by
    exact slide_preserves ⟨fun _ => z.alt.diag _,fun _ _ => z.alt.skew _ _⟩
      (fun i j n => z.filtered (i:=a i) (j:=a j) n)
  have y := (turn_preserves K ((z.stage 0).q ∘ a) (pull a (pull e T))).mul f.inv
  rw [slide_inv,←price_sub,←start_price z e T v] at y
  exact (slide_filter ..).mp (Preserves.left q y rfl).filtered

theorem boundary (i : V) (x : z.contact = Route.roots (z.stage 0))
    (p : Fits S (cell (z.stage 0) i) P) (M : Polar.Change V K) :
    Boundary S (cell (z.stage 0) i) P (z.stage 0).q (value z e T v 0) M
      (convert (transport z e T v 0 (Nat.zero_le _)) M S.pick)
      (Route.leaf ((z.stage 0).nodes ((z.stage 0).m i))) (incoming e v) (pull e T) := by
  refine ⟨p,fun i _ => congrFun (start_price ..) i,legal h i,?_⟩
  intro U _ _ a s
  have w : z.contact.submatrix a a =
      (Route.leaf ((z.stage 0).nodes ((z.stage 0).m i))).submatrix a a := by
    rw [x]
    exact Matrix.ext fun i j => Route.roots_at (s.mem i) (s.mem j)
  rw [part_block s (grouped h _) (Closed.level _ i),first_map h s,w]


end Live

end
end FastLDMI.Tier.Rewrite
