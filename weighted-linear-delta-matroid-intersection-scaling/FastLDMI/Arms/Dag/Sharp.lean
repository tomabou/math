import FastLDMI.Arms.Dag.Script

/-! # Soundness of the three reconstruction marks -/
open Finset
namespace FastLDMI.Arms.Dag.Sharp

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J : Finset I} {i j k a b : I} {φ : I → I}
    {M : I → Symbol I K} {x y z : Symbol I K} {ρ : I → K}
    {P Q : Script I K} {d : Term I K} {u : ℕ}

theorem lift (o : Ordered (view M ρ)) (c : Clan (view M ρ) A L s (z.atRow ρ))
    (r : A ⊆ L) (m : Ratio (L \ s) (z.atRow ρ) (x.atRow ρ))
    (k : Ordinary A (x.atRow ρ)) (a : Sharp M L z y ρ P) :
    Sharp M L x y ρ (.lift s x P) := by
  intro _ _ p
  cases p with
  | lift e g =>
    obtain ⟨j,b⟩ := a _ _ e
    have h := g.change (η := ρ)
    refine ⟨j.lift o c r m k h,?_⟩
    rw [card_union_of_disjoint ((c.avoid o j.live j.two).mono_right (h.track o).sub)]
    exact Nat.add_le_add_right b _

theorem pick (o : Ordered (view M ρ)) (l : Last L (x.atRow ρ) (y.atRow ρ) i)
    (n : x.r i ≠ 0) (z : y.r i = 0) (a : Sharp M L (M i) y ρ P) :
    Sharp M L x y ρ (.add i P) := by
  intro _ _ p
  cases p with
  | add e =>
    obtain ⟨j,b⟩ := a _ _ e
    have v := j.two.height o j.live (i := i) (fun j m e => by
      rcases e with p|p
      · exact o.low i _ p
      exact lt_of_le_of_ne (l.2.2 _ m (.inr p)) (fun k => p (k.symm ▸ z)))
    exact ⟨j.pick o l n z,by rw [card_insert_of_notMem v.out];omega⟩

theorem base (o : Ordered (view M ρ)) (l : Quiet L (x.atRow ρ) (y.atRow ρ)) :
    Sharp M L x y ρ (.say (x.minor y)) := by
  intro _ _ p
  cases p with
  | say e =>
    rw [Symbol.minor_val] at e
    exact ⟨Opt.empty o l e,le_rfl⟩

theorem direct (b : Base (view M ρ) A L) (a : ¬Ordinary A (x.atRow ρ))
    (m : Ordinary A (y.atRow ρ)) (z : ∀ i ∈ L \ A, x.r i = 0) :
    Sharp M L x y ρ (.lift A y (.say x.e)) := by
  intro _ _ p
  cases p with
  | lift e g =>
    cases e with
    | say h =>
      rw [empty_union,zero_add]
      exact ⟨private_direct b a m g.change z h,le_rfl⟩

theorem one (b : Base (view M ρ) A L) (a : ¬Ordinary A (x.atRow ρ))
    (m : Ordinary A (y.atRow ρ)) (n : High (L \ A) (x.atRow ρ) i) :
    Sharp M L x y ρ (.add i (.lift A y (.say (M i).e))) := by
  intro _ _ p
  cases p with
  | add e =>
    cases e with
    | lift r g =>
      cases r with
      | say h =>
        rw [empty_union,zero_add]
        have d := g.change (η := ρ)
        have v := (d.track b.upper).sub
        exact ⟨private_one b a m d n h,by
          rw [card_insert_of_notMem (fun e => (mem_sdiff.mp n.1).2 (v e))]⟩

end FastLDMI.Arms.Dag.Sharp
