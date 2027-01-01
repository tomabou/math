import FastLDMI.Audit.LiveMM.Bounds
import FastLDMI.Audit.LiveMM.Panels
import FastLDMI.Audit.LiveMM.Headers
import FastLDMI.Audit.Static

/-! One finite family of signed tables, shared across fields and dimensions. -/

namespace FastLDMI.Audit.LiveMM
open MM MM.Schur

variable {F : Type} [Field F] {m n k : ℕ}

theorem dispatch (r : Static.Registry) (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    bank r.bank N X Y =
      (let i := Bank.choose r.steps N k
       let s := r.entries.get i.value
       let p := multiply s.seed N X Y
       ⟨p.value,i.cost+1+1+1+p.cost⟩) := rfl

theorem on_constants {g : Kernels} {ε S T B C : ℝ} (u : Realizes g ε S T B C) :
    Checked (Static.constants g).kernels ε S T B C := by
  rw [Static.kernels_constants]
  exact checked u

theorem family {ε : ℝ} (e : 0 < ε) :
    ∃ t : Static.Constants, ∃ S T B C : ℝ,
      Realizes t.kernels ε S T B C ∧ Checked t.kernels ε S T B C := by
  obtain ⟨t,S,T,B,C,u⟩ := Static.existence e
  exact ⟨t,S,T,B,C,u,checked u⟩

end FastLDMI.Audit.LiveMM
