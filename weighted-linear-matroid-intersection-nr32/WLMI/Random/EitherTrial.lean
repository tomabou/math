import WLMI.Uniformity.TwinWide

/-! # Trying two checked programs with independent tapes -/
noncomputable section
namespace WLMI.LV
open Model
variable {K X Y Ω Γ : Type} [Field K] [DecidableEq K] {x : X} {P : Y → Prop}
  {m l t u : ℕ} {p : Program K X (Option Y) Ω} {q : Program K X (Option Y) Γ}

def merge (p : Program K X (Option Y) Ω) (q : Program K X (Option Y) Γ) :
    Program K X (Option Y) (Ω × Γ) :=
  ⟨.pair p.coins q.coins,
    .option (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) p.code)
      (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .snd))) q.code)
      (.seq (.atom .snd) (.atom .some))⟩

theorem merge_eq (p : Program K X (Option Y) Ω) (q : Program K X (Option Y) Γ)
    (x : X) (w : Ω × Γ) :
    ((merge p q).run x w).1 = retain (q.run x w.2).1 (p.run x w.1).1 := by
  simp only [Program.run,merge,retain,Cmd.run,addCost]
  cases (p.code.run (x,w.1)).1 <;> rfl

theorem merge_safe (hp : Safe p x P) (hq : Safe q x P) : Safe (merge p q) x P := by
  intro w y he
  rw [merge_eq,retain.eq_def] at he
  split at he
  · exact hq w.2 _ he
  · rename_i h
    exact hp w.1 _ (h.trans he)

theorem merge_fast (hp : Fast p x t) (hq : Fast q x u) :
    Fast (merge p q) x (t+u+20) := by
  intro w
  have ht := hp w.1
  have hu := hq w.2
  simp only [Program.run,merge,Cmd.run,Atom.ticks,addCost,Source.cost] at ht hu ⊢
  cases (p.code.run (x,w.1)).1 <;> simp only <;> omega

variable [Fintype Ω] [Fintype Γ]

theorem Success.relax (hp : Success p x m) (hm : m ≤ l) : Success p x l :=
  success_iff.mpr ((success_iff.mp hp).trans (Nat.mul_le_mul_right _ hm))

theorem merge_success (h : Success p x m ∨ Success q x m) :
    Success (merge p q) x m := by
  have ht (A : Type) [Fintype A] : mass (fun _ : A => True) = Fintype.card A := by simp [mass]
  rw [success_iff,Fintype.card_prod]
  cases h with
  | inl hp =>
    apply (Nat.mul_le_mul_right (Fintype.card Γ) (success_iff.mp hp)).trans
    rw [mul_assoc,← ht Γ,← mass_both]
    apply Nat.mul_le_mul_left
    apply mass_mono
    intro w hw
    rw [merge_eq,retain.eq_def]
    split <;> simp_all
  | inr hq =>
    apply (Nat.mul_le_mul_left (Fintype.card Ω) (success_iff.mp hq)).trans
    rw [mul_left_comm,← ht Ω,← mass_both]
    apply Nat.mul_le_mul_left
    apply mass_mono
    intro w hw
    rw [merge_eq,retain.eq_def]
    split <;> simp_all

mirror_code WLMI.LV.merge

end WLMI.LV
