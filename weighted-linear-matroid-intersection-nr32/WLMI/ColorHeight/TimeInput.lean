import WLMI.ColorHeight.TimeBudget
import WLMI.ColorHeight.TimeRows

/-! # Real growth at a signed digit interface, irrespective of reader cost -/
noncomputable section
namespace WLMI.ThreadBits.Digits.RealTime
open Model LV Height Height.Flow BodyHeight
open Twin (Link tree)
open WeightBits (Ext)
variable {K X Y Z : Type} [Field K] [DecidableEq K]
    {k q w a b c : ℕ} {C : Machine K}
    {I : Link X X} {J : Link Y Y} {H : Link Z Z}
    {A : Inv q X} {B : Inv q Y} {F : Inv q Z} {p : Jet K X Y} {r : Jet K Y Z}
set_option maxHeartbeats 500000

namespace Keep

theorem input (P : Pull C)
    {f : X → Y} (c : Build K f a) (hc : Twin.Program C.link I J c.program c.program)
    (hf : ∀ s x, A s x → C.safe k (tree c.program) (I.repr x) → ∃ t, Ext s (w*b) t ∧ B t (f x))
    {m : ℕ} (hd : Keep C k q w J B F r m) :
    Keep C k q w I A F (r.input c) (b+m) := by
  intro s x u hx ok
  have ho := (P.seq (P.pair (P.seq ok).1).1).2
  erw [C.out_fst] at ho
  obtain ⟨t,ht,hy⟩ := hf s x hx ho
  obtain ⟨z,hz,hu⟩ := hd t (f x) u hy (JetBound.subinput P c hc x u ok)
  erw [Flow.input,Nat.mul_add]
  exact ⟨z,ht.trans hz,hu⟩

theorem pre (P : Pull C) (D : Ledger C k q w)
    {f : X → Y} (c : Build K f a) (hc : Twin.Program C.link I J c.program c.program)
    (hd : Keep C k q w J (fun s => Holds s J) F r b) :
    Keep C k q w I (fun s => Holds s I) F (r.input c) (a+b) := by
  apply input P c hc _ hd
  intro s x hx ho
  obtain ⟨t,h,hy⟩ := D.run hc x s ho hx
  rw [(c.spec x).1] at hy
  exact ⟨t,h.more (Nat.mul_le_mul_left _ (c.spec x).2),hy⟩

theorem post (P : Pull C) (hp : Keep C k q w I A B p b)
    {f : X × Y → Z} (c : Build K f a)
    (hf : ∀ s t m x y, Ext s m t → A s x → B t y → F t (f (x,y))) :
    Keep C k q w I A F (p.carry.applyB c) b := by
  intro s x u hx ok
  have he : Good C k I p x u := (P.pair (P.seq ok).1).2
  obtain ⟨t,ht,hy⟩ := hp s x u hx he
  erw [Flow.post,Flow.carry]
  exact ⟨t,ht,hf _ _ _ x _ ht hx hy⟩

end Keep
end WLMI.ThreadBits.Digits.RealTime
