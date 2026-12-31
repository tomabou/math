import Rank2.UniformExtension.Trace

/-! A branch is chosen by the actual flag returned by the simulated
test. Agreement for the selected branch is required only on the live
coordinates left by that test. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM
variable {n w : ℕ} {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    {s : Spectrum n K L} {A B C : Shape} {Y : Yield}

omit [DecidableEq K] [DecidableEq L] in
theorem Check.change {α β : Type} {c b : ℕ} {E : State n K}
    {p : Act n K α} {t v : Fin n → Run β} {R : Fin n → α → β → Prop}
    (h : Check s c R E p t b)
    (e : ∀ i, s.Live (graph E) i → (t i).val = (v i).val ∧ (t i).work ≤ (v i).work) :
    Check s c R E p v b := by
  refine ⟨h.valid,fun i hi => ?_⟩
  obtain ⟨hl,hr,hw⟩ := h.trace i hi
  obtain ⟨he,hc⟩ := e i hl
  exact ⟨hl,he ▸ hr,hw.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hc) _)⟩

theorem Traces.cond {p : Tape A (.one .flag)} {q r : Tape A (.one B)}
    (hp : Traces s w p) (hq : Traces s w q) (hr : Traces s w r) :
    Traces s w (p.cond q r) := by
  intro E x u he hx
  have a := hp E x u he hx
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=64*(q.size+r.size)) ?_).widen (by omega)
  let v := (run n K p x E).val.2
  have hh (i) (hi : s.Live (graph (run n K p x E).val.1) i) :
      v = (p.exec (fun _ => 0) (u i)).val := a.keepVal i hi
  by_cases h : v = true
  · rw [ite_eq_left h]
    refine ((hq _ x u a.valid (a.keep hx)).widen (by omega : 64*q.size ≤ _)).change ?_
    intro i hi
    rw [← hh i hi,h]
    simp [Run.step]
  rw [ite_eq_right h]
  refine ((hr _ x u a.valid (a.keep hx)).widen (by omega : 64*r.size ≤ _)).change ?_
  intro i hi
  rw [← hh i hi,ite_eq_right h]
  simp [Run.step]

theorem Traces.isZero (hc : Extension.Correct s w (panels n).gates)
    {p : Tape A (.one .num)} (hp : Traces s w p) : Traces s w p.isZero := by
  intro E x u he hx
  have a := hp E x u he hx
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=32) ?_).widen (by omega)
  exact checked_probe hc a.valid a.keepVal

theorem Traces.op (hc : Extension.Correct s w (panels n).gates)
    {p q : Tape A (.one .num)} (hp : Traces s w p) (hq : Traces s w q) (o : Arith) :
    Traces s w (.op o p q) := by
  intro E x u he hx
  have a := hp E x u he hx
  have b := hq _ x u a.valid (a.keep hx)
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=64*q.size+32+8) ?_).widen (by omega)
  refine b.follow (b':=32) ?_
  exact checked_bin hc b.valid (b.keep a.keepVal) b.keepVal o

end Rank2.UniformExtension.Virtual
