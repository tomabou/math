import USimCode

/-! # Simulation buffer initialization and lookups -/

set_option autoImplicit false
namespace SymbolicRank.Uniform

variable {F : Type} [Field F] {b : ℕ} {s : Tape F}
    {virt : Tape (Aux F)} {buf : Array (Representation b)}

theorem Sim.inputs (s : Tape F) {v : Vector (Representation b) s.data.size}
    (correct : ∀ i : ℕ, ∀ hi : i < s.data.size,
      v[i] = Representation.constant b (.cell i)) :
    Sim s v.toArray (⟨s.data.map (constants F)⟩ : Tape (Aux F)) := by
  refine ⟨by simp only [Vector.size_toArray,Array.size_map],?_⟩
  intro i hi
  simp only [Array.size_map] at hi
  have hv : i < v.toArray.size := by rw [Vector.size_toArray]; exact hi
  rw [Job.buffered,Array.getElem?_eq_getElem hv,Option.getD_some,
    Vector.getElem_toArray,correct i hi]
  have valid : s.valid (.cell i) := hi
  exact (Tape.Rep.read b valid).congr (by simp [Tape.read,hi])

variable [Height F] [DecidableEq F]

theorem Checks.readSim (sim : Sim s buf virt) {a : Slot} (ok : virt.valid a) :
    Checks s (Job.readSim buf a) 4 0 (fun t x => t.Rep x (virt.read a)) := by
  unfold Job.readSim
  refine (Checks.visit s 0).bind' (d := 0) le_rfl le_rfl ?_
  exact fun _ st _ _ => .done ((sim.lookup ok).use st)

theorem Checks.initSim (s : Tape F) (hb : 1 ≤ b) :
    Checks s (Job.initSim b s.data.size) (100 * (s.data.size+1)) 0
      (fun t buf => Sim t buf ((⟨s.data.map (constants F)⟩ : Tape (Aux F)).push (auxGen F))) := by
  unfold Job.initSim
  refine (Checks.build (s := s) (c := 0) (H := 0)
    (P := fun i : Fin s.data.size => fun _ x => x = Representation.constant b (.cell i.val))
    (fun _ _ _ _ _ eq => eq) ?_ _ le_rfl).bind' (d := 4) (by omega) le_rfl ?_
  · exact fun _ _ _ => Checks.done rfl
  · intro t st v correct
    refine (Checks.save t 0 v (Representation.gen b)).bind' (d := 0) le_rfl le_rfl ?_
    rintro u tu _ rfl
    refine Checks.done ?_
    rw [Vector.toArray_push]
    exact ((Sim.inputs s correct).use (st.trans tu)).push (Tape.Rep.gen u hb)

namespace Sim

theorem gate_budget (c b : ℕ) :
    4 + (4 + (auxFee b + (4 + c * (auxFee b+100)))) ≤ (6+c) * (auxFee b+100) := by
  rw [Nat.add_mul 6 c]
  omega

theorem test_budget (c b : ℕ) :
    4 + (auxFee b + (4 + c * (auxFee b+100))) ≤ (4+c) * (auxFee b+100) := by
  rw [Nat.add_mul 4 c]
  omega

theorem visit_budget (c b : ℕ) :
    4 + c * (auxFee b+100) ≤ (4+c) * (auxFee b+100) := by
  rw [Nat.add_mul 4 c]
  omega

end Sim
end SymbolicRank.Uniform
