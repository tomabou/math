import NR53.BookProgram

/-! The cost of setting the flags from the ordinary answer is absorbed by the same tree bound. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Ordinary
variable {y : Answer} {X : Type}

universe u

theorem from_masks (F : Type) [Field F] [DecidableEq F] (e : 0 < δ) :
    ∃ (p : Code F (Pair F) (Return F)) (K : ℕ),
      ∀ (a : Argument F) (y : Answer) (z : Region) (C : Return F → Prop),
        Call.{u} F (feed a y) z C →
          ∃! v : Return F × ℕ, Returns p (a,y) v.1 v.2 ∧ C v.1 ∧
            (v.2:ℝ) ≤ K * target δ z.m z.N := by
  obtain ⟨p,k,r⟩ := solve.{u} F e
  obtain ⟨t,h,q⟩ := paid_feed (F:=F)
  refine ⟨t.seq p,2*h+k,fun a y z C x =>
    ⟨(t.seq p).run (a,y),⟨rfl,?_⟩,fun _ d => d.1.symm⟩⟩
  have s := x.bound
  rw [size_feed] at s
  have u : 1 ≤ target δ z.m z.N := target_one e z.shape.one (z.shape.one.trans_le z.shape.le)
  have w : (size a:ℝ) ≤ target δ z.m z.N := (Nat.cast_le.mpr s).trans (target_ge e _)
  have l : ((t.run (a,y)).2:ℝ) ≤ 2*h * target δ z.m z.N := by
    apply (q (a,y)).2.trans
    dsimp only
    nlinarith
  obtain ⟨v,⟨m,n,o⟩,_⟩ := r _ z C x
  unfold Returns at m
  have g : (t.run (a,y)).1 = feed a y := (q (a,y)).1
  simp only [Code.run,g,m]
  refine ⟨n,?_⟩
  push_cast
  linarith

end Book
end NR53.Recovery
