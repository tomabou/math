import NR15.Tier.StudyMotion
import NR15.Tier.StudyMileage
/-! Original signed input to the final, pristine panel, its
one-colour query, and the saturated cabinet after the long walk. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Study.Record
open NR53 NR53.Front NR53.Phys NR53.Phase NR15.Digit Finset
variable {F : Type} [Field F] [DecidableEq F] {σ : ℝ} {s : Passes F σ}
  (u : Record s) (j : SignedTerminal.Job F)

abbrev node (s : Passes F σ) (j : SignedTerminal.Job F) := live s (last j)
abbrev leaf := u.sheet j (count j)
abbrev rotated := reset (node s j) (u.leaf j)
abbrev query := u.a j (count j)
abbrev degree₀ := u.level+6
abbrev payload (y : Cabinet F × Grid F) :=
  (source (node s j) (u.rotated j) (u.query j),y)

theorem leaf_ok : Thin (node s j) (u.leaf j) := ⟨u.completed _ (strict j s (count j)),u.small _⟩

theorem rotated_ok : Thin (node s j) (u.rotated j) := (u.leaf_ok j).cert.thin

theorem delivered (h : 3/2 < σ) :
    ∃ Y : SignedTerminal.Job F → Cabinet F × Grid F,
      Paced F SignedTerminal.Job.input (fun i => u.payload i (Y i))
        (fun i => i.t.per σ u.degree₀) (fun i => stop i s) ∧
      ∀ i, Produced (node s i) (u.rotated i) (u.query i) (Y i) := by
  have n : 6 ≤ u.degree₀ := by unfold degree₀;omega
  have c (i : SignedTerminal.Job F) :
      ∃ b : Witness (node s i) (u.rotated i), b.One (u.query i) := by
    obtain ⟨b⟩ := (u.rotated_ok i).cert.witness
    exact ⟨b,u.tested_one i _ b⟩
  obtain ⟨Y,r,y⟩ := motion h n u.delay u.leaf_ok u.query c
  have p := (u.pay_final h.le).mono (U:=fun i => i.t.per σ u.degree₀)
    (fun i => task_mono (σ:=σ) i.t (show u.level+1 ≤ u.degree₀ by unfold degree₀;omega))
  have q := pay_reset h (show 2 ≤ u.degree₀ by omega) u.delay u.leaf_ok
  have a : (fun i => (node s i).bill σ u.degree₀) = (fun i => i.t.per σ u.degree₀) :=
    funext fun i => eq_bill s (last i) _
  have b : (fun i => (node s i).limit s.delay) = (fun i => stop i s) :=
    funext fun i => eq_limit s (last i)
  rw [a,b] at q r
  refine ⟨Y,?_,y⟩
  have v := (p.fst.pair p.snd.fst).seq q
  exact (p.fst.pair (v.fst.pair p.snd.snd)).pair (p.seq r)

end NR15.Tier.Study.Record
