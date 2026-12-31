import Rank2.OnlineExtension.Contract
import Rank2.OnlineExtension.Price

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 600000
namespace Rank2.OnlineExtension
open Online Assembly Extension Compress Polynomial
variable {d m n p C c a b t u v w l r h j G k i : ℕ}
    {K : Type} {X Y Z : ℝ} {δ ε : ℝ} {P Q H : ℕ[X]}
    {q s : Pass d m} {f : Inspect m} {full : Bool}

/-- Executable data, independent of all input dimensions. The two
functional indices are erased. The remaining procedures share one
configuration for inspecting the rank after the search. -/
structure Kernel where
  l : ℕ
  c : ℕ
  u : ℕ
  a : ℕ
  b : ℕ
  main : Guard Plan
  warm : Guard Plan
  mainRun : BoundedExec main.spec c b
  warmRun : Executes warm.spec u a
  rank : UniformMM.Config

namespace Kernel

def run (k : Kernel) : Family k.l :=
  fun full m _K _ _ h z B =>
    supply (online full k.main k.warm k.mainRun k.warmRun k.rank (capacity k.l m) m) h z B

noncomputable def search (k : Kernel) (m : ℕ) : Pass (capacity k.l m) m :=
  k.main.spec _ _ _ _

noncomputable def retry (k : Kernel) (m : ℕ) : Pass (capacity k.l m) m :=
  k.warm.spec _ _ _ _

theorem solves (k : Kernel) (full : Bool)
    (hq : Stage.Achieves (k.search m) (2*m) 0 w P)
    (hs : Stage.Achieves (k.retry m) 2 0 t Q)
    (hh : Envelopes Q H) (hf : Inspects (checkPlan k.rank m) v G)
    {R : ℕ[X]} (hr : ∀ b, answerH P Q H m (capacity k.l m) G b ≤ R.eval (m+b)) :
    Solves (k.run full m) full
      (fee k.l m k.c k.u k.a k.b (answerW full m w t v)) (fun b => R.eval (m+b)) where
  same := fun g h z B =>
    supply_same (online full k.main k.warm k.mainRun k.warmRun k.rank (capacity k.l m) m) g h z B
  ok := by
    intro K _ _ g b z B hb hz
    exact (supplied (online full k.main k.warm k.mainRun k.warmRun k.rank
      (capacity k.l m) m) hq hs hh hf hb hz).mono le_rfl (hr b)

end Kernel

theorem heights (P Q H : ℕ[X]) (l G : ℕ) :
    ∃ R : ℕ[X], ∀ m b, answerH P Q H m (capacity l m) G b ≤ R.eval (m+b) := by
  let L := fun x : ℕ × ℕ => x.1+x.2
  have hm : Poly L Prod.fst := Poly.basic fun _ => Nat.le_add_right ..
  have hb : Poly L Prod.snd := Poly.basic fun _ => Nat.le_add_left ..
  have hw := (Poly.const _ 1).add hm
  have hd : Poly L (fun x => capacity l x.1) := by
    simp only [capacity,pow_two]
    exact (Poly.const _ l).mul (hw.mul hw)
  have hu := hb.add (Poly.const _ 5)
  have hg := Poly.const L G
  have hv := hu.add (pass_poly P hm hd hg hu (Poly.const _ 2))
  have hx := (hu.add hd).add hm
  have hi := (Poly.const _ 2).add (Poly.eval P hx)
  have hs := hi.add (hm.mul (Poly.eval Q hx))
  have hr := Poly.eval H ((((hm.add hd).add hg).add hu).add hs)
  obtain ⟨R,hR⟩ := hv.add hr
  exact ⟨R,fun m b => hR (m,b)⟩

end Rank2.OnlineExtension
