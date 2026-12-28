import GMP.Panels.Decoder.SweepBits

namespace GMP.Panels.Decoder

open GMP.Graphic GMP.Small Finset
open scoped Classical

variable {p : ℕ} {x y z : Fin p} {v w : Fin (p+1)}
  {b c r : Bit} {u t f g : Fin p → Bit} {a d : Fin (p+1) → Bit}

namespace Stroke

open GMP.Tour
variable (S : Stroke p)


structure Timeline (S : Stroke p) where
  pos : Fin (2*p) ≃ Event p
  inc : StrictMono (S.rank ∘ pos)

namespace Timeline

variable {S} (T : Timeline S)

def seen (k : ℕ) (e : Event p) := (T.pos.symm e).val < k

def present (k : ℕ) (x : Fin p) :=
  S.tree x = true ∧ T.seen k (x,false) ∧ ¬ T.seen k (x,true)

theorem before (i : Fin (2*p)) (e : Event p) :
    T.seen i.val e ↔ S.rank e < S.rank (T.pos i) := by
  simpa [Function.comp_def,seen] using (T.inc.lt_iff_lt (a:=T.pos.symm e) (b:=i)).symm

theorem next (i : Fin (2*p)) (e : Event p) :
    T.seen (i.val+1) e ↔ S.rank e ≤ S.rank (T.pos i) := by
  simpa [Function.comp_def,seen,Nat.lt_succ_iff] using
    (T.inc.le_iff_le (a:=T.pos.symm e) (b:=i)).symm

theorem before_marks (i : Fin (2*p)) (x : Fin p) :
    T.present i.val x ↔ S.inside x (S.rank (T.pos i)) := by
  simp [present,inside,T.before]

theorem after_marks (i : Fin (2*p)) (x : Fin p) :
    T.present (i.val+1) x ↔ S.after x (S.rank (T.pos i)) := by
  simp [present,after,T.next]

theorem added (i : Fin (2*p)) (e : Event p) :
    T.seen (i.val+1) e ↔ T.seen i.val e ∨ e = T.pos i := by
  rw [T.before,T.next,le_iff_lt_or_eq,S.rank_inj.eq_iff]

theorem last (e : Event p) : T.seen (2*p) e := (T.pos.symm e).isLt

end Timeline

end Stroke

end GMP.Panels.Decoder

