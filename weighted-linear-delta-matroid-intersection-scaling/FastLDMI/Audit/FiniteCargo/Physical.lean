import FastLDMI.Audit.FiniteCargo.Memory
import FastLDMI.Execution.Rows.Permit

/-! A finite row recovers the entire totalized input, including the default. Every live entry has an admissible address at the original read and write costs. -/

namespace FastLDMI.FiniteCargo
open LDMI Global Global.Slate Pulse
noncomputable section

variable {V W K : Type} {L : ℕ}

variable {A : Type} {v : Axis V} {g : Slate.Index V (Option A)}

theorem Rows.key [DecidableEq V] (h : Rows (v.len+1) g) {i : V} {k : ℕ} {a : A}
    (e : g i k = some a) : Slate.Rows.Serves v k := by
  apply Slate.Rows.serves_iff.mpr
  by_contra n
  rw [h i k (by omega)] at e
  contradiction

theorem Rows.set_exact [DecidableEq V] (h : Rows (v.len+1) g) (i : V)
    (j : Fin (v.len+1)) (a : Option A) :
    let f := Slate.Rows.set (Slate.Rows.limit v g) i j a
    let p := Slate.record g i j.val a
    total f.val = p.val ∧ f.time = p.time := by
  obtain ⟨z,t⟩ := Slate.Rows.set_exact g i j a
  dsimp only
  rw [z]
  exact ⟨(h.change i j.isLt a).finite,t⟩

open Global.Cache
variable {T I : Type} [DecidableEq T] [DecidableEq I] [Field K]
  {n : ℕ} {r : Rig T I K n} {G : Cargo T I K}

theorem Fixed.expose (h : Fixed r (r.axes.len+1) G) :
    G = none ∨ ∃ x : Dock T I K n, G = stored x ∧
      total (Slate.Rows.limit r.axes x.2.1) = x.2.1 ∧
      total (Slate.Rows.limit r.axes x.2.2.1) = x.2.2.1 := by
  rcases h with h | ⟨x,e,f⟩
  · exact Or.inl h
  exact Or.inr ⟨x,e,f.finite⟩

end
end FastLDMI.FiniteCargo
