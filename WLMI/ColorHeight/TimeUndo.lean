import WLMI.ColorHeight.TimeStack

/-! # Only the second price row increases in a panel rewind -/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open Model Panel
variable {K : Type} [Field K] [DecidableEq K]
    {n d l k τ h j t M χ b : ℕ}
set_option maxHeartbeats 500000

structure Increases (m : ℕ) (x y : Portal.Header n) : Prop where
  cost : y.cost = x.cost
  left : y.2.1.1 = x.2.1.1
  right : ∀ i, ∃ a : ℕ, a ≤ m ∧ y.2.1.2 i = x.2.1.2 i + a

namespace Increases

theorem refl (x : Portal.Header n) (t : ℕ) : Increases t x x :=
  ⟨rfl,rfl,fun _ => ⟨0,Nat.zero_le _,by simp⟩⟩

theorem more {x y : Portal.Header n} (a : Increases h x y) (hh : h ≤ t) : Increases t x y :=
  ⟨a.cost,a.left,fun i => by
    obtain ⟨m,hm,he⟩ := a.right i
    exact ⟨m,hm.trans hh,he⟩⟩

theorem trans {x y z : Portal.Header n} (a : Increases h x y) (b : Increases t y z) :
    Increases (h+t) x z :=
  ⟨b.cost.trans a.cost,b.left.trans a.left,fun i => by
    obtain ⟨m,hm,he⟩ := a.right i
    obtain ⟨p,hp,hf⟩ := b.right i
    exact ⟨m+p,Nat.add_le_add hm hp,by rw [hf,he,add_assoc,Nat.cast_add]⟩⟩

theorem one (T : ℕ) (v : Portal.Header n) (i : Layer.Triple n (n+n)) (j : Option (Fin n)) :
    Increases 1 v (Panel.revise T v i j) := by
  refine ⟨rfl,rfl,fun e => ?_⟩
  change ∃ a : ℕ, a ≤ 1 ∧ Layer.boost v.2.1.2 i.2.1 e = v.2.1.2 e + a
  by_cases h : e = i.2.1
  · exact ⟨1,le_rfl,by simp [Layer.boost,h]⟩
  · exact ⟨0,by decide,by simp [Layer.boost,h]⟩

variable (H : Press K l n d k τ) (hk : 0 < k) (T : ℕ)

theorem check (u : PopIn K n d k l) :
    Increases 1 u.2.2.2.1 (((checkedCode H hk T).program.run u).1.1) := by
  rw [((checkedCode H hk T).spec _).1,checked]
  split
  · exact one T u.2.2.2.1 u.2.1 (changes u).2.2
  · exact refl _ _

theorem pops (u : RunIn K n d k l) (s : Layer.Stack n (n+n)) (x : Walk K n d k) :
    Increases s.length x.1 (unwindRun (popRun H hk T u) s x).1.1 := by
  induction s generalizing x with
  | nil => exact refl _ _
  | cons g s ih =>
    have h := (check H hk T (u,g,s,x)).trans (ih (popRun H hk T u g s x).1)
    rw [List.length_cons,Nat.add_comm]
    exact h

theorem undo (u : RunIn K n d k l) :
    Increases u.2.1.length u.2.2.1 ((Panel.undo H hk T).run u).1.1 :=
  pops H hk T u u.2.1 u.2.2

end Increases

end WLMI.ThreadBits.Digits.RealTime
