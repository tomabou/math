import FastLDMI.Global.Finder.Leaf

/-! # Transport along a terminal price flip -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
variable {P : Input V K} {L M A : Matrix V V K}
    {k : U} {h : V} {q : V → ℤ} {e : U → V} {c : V → Prop}
    {φ : V → K} {l : ℤ} {x : Bed V K}
    {z : Twig V K} {u : Record U K} {a : U → Prop} {D : Finset U}


theorem single (p : Board k u) (f : Firm k (P.tile e q L))
    (s : ∀ i j : U, i = j) :
    p.exact (P.tile e q L) (· ⊆ D) := by
  have z (i : u.indices) : p.flag.support i = ∅ := (p.empty _ i.property).mpr (s _ _)
  have r (i : u.indices) (a : U → K) : (p.flag.arm i).reads a ↔ a k ≠ 0 := by
    change a ⬝ᵥ u.vector i.val ≠ 0 ↔ _
    rw [s i.val k,p.unit,Star.dot_unit]
  have only (d : Finset U) (w : (P.tile e q L).legal d) : d = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro i a
    obtain ⟨j,_,_,n⟩ := w i a
    exact n (s i j)
  constructor
  · intro i
    rw [z]
    exact ⟨_,f.vacuum (empty_subset D)⟩
  · intro d v w a t
    rw [only d w.2.1] at w
    exact ⟨p.blank,(r p.blank a).mpr ((f.empty_read w).mp t)⟩
  · intro i v w a _
    rw [z] at w
    exact (f.empty_read w).trans (r i a).symm
  intro _ d _ sub w
  exact (sub.2 ((only d w.2.1).symm ▸ empty_subset _)).elim

variable (a : Surface P All x L) {t D : Finset V}

theorem adjusted (s : Singles P t) (b : Alt P.mat) (v : Honest P)
    (j : Names x.m) {u : Record (Part (name x.m) j) K}
    (p : Board (a.ports j) u)
    (d : p.exact (Outputs P x L id j) (· ⊆ cut (name x.m) j D)) :
    p.exact (cover P x L t j) (· ⊆ cut (name x.m) j D) := by
  by_cases z : ∃ k : Part (name x.m) j, k.val ∈ t
  · obtain ⟨k,m⟩ := z
    have w := a.single_at k.val (s _ m)
    have y : x.m k.val = j.val := congrArg Subtype.val k.property
    rw [y] at w
    exact single p (embedded b v (w.face b _) (a.child (Span.all V) j) rfl)
      (w.eq (a.child (Span.all V) j))
  have g : (flipPrice x.q t) ∘ (Subtype.val : Part (name x.m) j → V) =
      x.q ∘ Subtype.val := by
    funext i; exact if_neg (fun e => z ⟨i,e⟩)
  have e : cover P x L t j = P.pieces id x.q L (name x.m) j := by
    change P.tile Subtype.val (flipPrice x.q t) L = P.tile Subtype.val x.q L
    rw [Input.tile,Input.tile,g]
  rw [e]
  exact d

end
end FastLDMI.Global.Finder
