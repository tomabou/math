import FastLDMI.Shade.Trace

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

theorem stay_idle (w : History n B P Q D C h q L τ z M) (g : quiet D C) (i : V) :
    travel D C i (tree h q τ) = travel D C i z.out := by
  cases w with
  | idle | leaf => rfl
  | fork a =>
    obtain ⟨i,u,v⟩ := a
    exact (marked u v g).elim

theorem root_of (v : Children n P Q C x M F Z) (s : i ∈ part C x.m h) :
    part C (start C x F).m ((start C x F).m i) =
      part (part C x.m h) (F h).out.m ((F h).out.m i) := by
  obtain ⟨k,g⟩ := mem_part.mp s
  subst h
  have e := Armed.start_label x F (mem_part.mpr (show i ∈ C ∧ x.m i = x.m i from ⟨k,rfl⟩))
  ext j
  simp only [mem_part]
  constructor
  · rintro ⟨p,c⟩
    have d := c
    rw [Armed.label x F p,Armed.label x F k] at d
    have r := v.refines p k d
    exact ⟨⟨p,r⟩,by rw [← e,← c,Armed.start_label x F (mem_part.mpr ⟨p,r⟩)]⟩
  rintro ⟨⟨p,r⟩,a⟩
  exact ⟨p,by rw [e,Armed.start_label x F (mem_part.mpr ⟨p,r⟩),a]⟩

theorem at_start (v : Children n P Q C x M F Z) (s : i ∈ part C x.m h) (D : Finset V) :
    travel D C i (start C x F) = travel D (part C x.m h) i (F h).out := by
  have r := (v.known h (by
    have q := Armed.Sane.of_surface v.old.toSurface
    rw [← (mem_part.mp s).2]; exact q.root _ (mem_part.mp s).1)).forest.internal s
  rw [travel,root_of v s,Armed.start_label _ _ s,Armed.start_node x F r]; rfl

theorem at_low (s : i ∈ part C x.m h) (D : Finset V) :
    travel D C i x = travel D (part C x.m h) i (tree h x.q (x.nodes h)) := by
  rw [travel_tree,travel,(mem_part.mp s).2]

theorem stay_own (v : Children n P Q C x M F Z)
    (r : i ∈ part C x.m h) (s : j ∈ part C x.m h)
    (a : Stay D (part C x.m h) i j (tree h x.q (x.nodes h)) (F h).out 0) :
    Stay D C i j x (start C x F) 0 := by
  rw [Stay,at_start v r,at_low r,Armed.joint_low r s,Armed.joint_start v r s]; exact a


end
end FastLDMI.Shade
