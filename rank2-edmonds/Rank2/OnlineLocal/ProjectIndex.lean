import Rank2.OnlineLocal.InitialIndex

/-! Project a child by evaluating the parent's answer once.
The original source duplicates a zero-cost projection.  For the
executable bound the duplication would be significant; common
subexpression elimination is justified by equality of value and peak. -/
set_option autoImplicit false
namespace Rank2.Online.EC
variable {A B : Wire} {p q : Code A B} {c a : ℕ}

@[macro_inline] def share (e : EC p c a)
    (he : ∀ (K : Type) [Field K] [DecidableEq K] (h : K → ℕ) (x : A K),
      (p.run h x).val = (q.run h x).val ∧ (p.run h x).peak = (q.run h x).peak ∧
      (p.run h x).work ≤ (q.run h x).work) : EC q c a where
  run := e.run
  same := e.same
  ok := by
    intro K _ _ N h x y hx
    have ht := e.ok h hx
    obtain ⟨hv,hp,hw⟩ := he K h y
    refine ⟨?_,ht.peak.trans hp,ht.paid.extend
      (Nat.add_le_add_right (Nat.mul_le_mul_left c hw) a) (Nat.add_le_add_left hw N)⟩
    rw [←hv]
    exact ht.rep.mono (Nat.add_le_add_left hw N)

end Rank2.Online.EC

namespace Rank2.OnlineLocal.Block
open Online Keys.Tree
variable {m n a c : ℕ} {A : Wire} {l r t : Keys.Tree (Line m)}
    {p : Code A ((fork l r).Input n)}

@[macro_inline] def west (e : EC p c a) :
    EC (subL l r p) c (a+8) := by
  let z := e.seq (EC.pair .fst (.seq (.seq .snd .snd) .fst))
  refine z.share ?_
  intro K _ _ h x
  simp only [subL,Code.run,Run.bind,Run.pure,Nat.add_zero,Nat.max_zero,max_self]
  exact ⟨trivial,trivial,Nat.le_add_right ..⟩

@[macro_inline] def east (e : EC p c a) :
    EC (subR l r p) c (a+8) := by
  let z := e.seq (EC.pair .fst (.seq (.seq .snd .snd) .snd))
  refine z.share ?_
  intro K _ _ h x
  simp only [subR,Code.run,Run.bind,Run.pure,Nat.add_zero,Nat.max_zero,max_self]
  exact ⟨trivial,trivial,Nat.le_add_right ..⟩

def compareAt (i j : Fin n) : EC (verify i j) 256 0 := by emit_ec

@[macro_inline] def atNode {q : Code A (t.Input n)} (i j : Fin n) (e : EC q c a)
    (hc : 256 ≤ c) : EC (check t i j q) c (2*a+8) :=
  ((EC.pair (.seq e .fst) (.seq (.seq e .snd) .fst)).seq
    ((compareAt i j).mono hc le_rfl)).pad (by omega)

end Rank2.OnlineLocal.Block
