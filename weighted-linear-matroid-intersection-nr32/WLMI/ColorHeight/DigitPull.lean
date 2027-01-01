import WLMI.ColorHeight.DigitGate

/-! # Recover the subcomputations already checked by a machine -/
noncomputable section
namespace WLMI.ThreadBits
open History BodyHeight Model PivotBits.TraceCheck
open Twin (tree Link)
variable {K X Y : Type} [Field K] [DecidableEq K] {k a : ℕ}
    {C : Machine K} {x : V} {p r : Twin.Tree}

structure Pull (C : Machine K) : Prop where
  seq : ∀ {k p r x}, C.safe k (.seq p r) x → C.safe k p x ∧ C.safe k r (C.out p x)
  pair : ∀ {k p r x}, C.safe k (.pair p r) x → C.safe k p x ∧ C.safe k r x

namespace Pull

theorem seq_raw (h : OK k (.seq p r) x) : OK k p x ∧ OK k r (out p x) := by
  unfold OK at *
  rw [ev_seq] at h
  exact ⟨fun e he => h e (List.mem_append_left _ he),
    fun e he => h e (List.mem_append_right _ he)⟩

theorem pair_raw (h : OK k (.pair p r) x) : OK k p x ∧ OK k r x := by
  unfold OK at *
  rw [ev_pair] at h
  exact ⟨fun e he => h e (List.mem_append_left _ he),
    fun e he => h e (List.mem_append_right _ he)⟩

theorem native : Pull nativeMachine := ⟨seq_raw,pair_raw⟩

theorem delay_raw {n : ℕ} (h : OK k (delay p n) x) : OK k p x := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (seq_raw h).2

theorem threaded {R : Runtime K} (H : Checks R) : Pull H.machine := by
  constructor
  · intro k p r x h
    change OK (H.fee k) (compile R.gates R.U (.seq p r)) (.prod R.load x) at h
    rw [compile] at h
    obtain ⟨ha,hb⟩ := seq_raw h
    rw [out_pair,out_atom] at hb
    exact ⟨(pair_raw ha).2,hb⟩
  · intro k p r x h
    change OK (H.fee k) (compile R.gates R.U (.pair p r)) (.prod R.load x) at h
    rw [compile] at h
    obtain ⟨ha,hb⟩ := pair_raw (delay_raw h)
    exact ⟨delay_raw ha,delay_raw hb⟩

theorem next (P : Pull C) (L : Laws C) {I : Link X X} {J : Link Y Y} {c : Cmd K X Y}
    (h : Twin.Program C.link I J c c) (x : X)
    (ok : C.safe k (.seq (tree c) r) (I.repr x)) :
    C.safe k r (J.repr (c.run x).1) := by
  rw [← L.run h]
  exact (P.seq ok).2

theorem after (P : Pull C) {I : Link X X} {J : Link Y Y} {f : X → Y} {c : Build K f a}
    (h : Twin.Program C.link I J c.program c.program) (x : X)
    (ok : C.safe k (.seq (tree c.program) r) (I.repr x)) :
    C.safe k r (J.repr (f x)) := by
  rw [← C.repr h]
  exact (P.seq ok).2

end Pull
end WLMI.ThreadBits
