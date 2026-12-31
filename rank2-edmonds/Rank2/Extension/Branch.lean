import Rank2.Extension.Serial

/-! Control flow in the small-characteristic simulation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Extension
open Run

variable {I K L : Type} [Fintype I] [DecidableEq I] [Field K] [Field L]
  [DecidableEq K] [DecidableEq L] {s : Spectrum I K L} {c : ℕ} {k : Kit I}
  {A B C : Wire}

namespace Sim
theorem branch (hc : 1 ≤ c)
    {t : Code A Flag} {t' : Machine I A Flag} {p q : Code A B} {p' q' : Machine I A B}
    (ht : Sim s c t t') (hp : Sim s c p p') (hq : Sim s c q q') :
    Sim s c (.cond t p q) (Machine.branch (A := A) (B := B) t' p' q') := by
  intro E x u hE hx
  let r := exec t' (E,x)
  have h := ht E x u hE hx
  let p₀ := if r.val.2 then p else q
  let p₁ := if r.val.2 then p' else q'
  have e : Sim s c p₀ p₁ := by
    unfold p₀ p₁
    split <;> assumption
  have hh := e r.val.1 x u h.1 (fun i hi => hx i (h.2 i hi).1)
  have hs : exec (Machine.branch (A := A) (B := B) t' p' q') (E,x) =
      r.bind fun z => (Run.step ()).bind fun _ => exec p₁ (z.1,x) := by
    simp only [Machine.branch,Machine.keep,exec,Code.run,Run.bind,Run.pure,step,
      zero_add,Nat.zero_max,p₁,r]
    split <;> rfl
  rw [hs]
  refine ⟨hh.1,fun i hi => ?_⟩
  obtain ⟨hl,hr,hw⟩ := hh.2 i hi
  obtain ⟨hl',htest,hw'⟩ := h.2 i hl
  have he : r.val.2 = (exec t (u i)).val := htest
  have es : exec (Code.cond t p q) (u i) = (exec t (u i)).bind
      fun _ => (Run.step ()).bind fun _ => exec p₀ (u i) := by
    unfold p₀
    rw [he]
    by_cases hb : (exec t (u i)).val = true <;>
      simp only [exec,Code.run,Run.bind,step] <;>
      simp only [exec] at hb <;> simp [hb]
  rw [es]
  refine ⟨hl',hr,?_⟩
  simp only [bind_work,step,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add hw' (Nat.add_le_add hc hw)

end Sim
end Rank2.Extension
