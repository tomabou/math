import NR15.Root.Precede

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F : Type} [Field F] [DecidableEq F]
    {ι : Type*} {X : Type} {x : ι → X} {t : ι → ℝ}
    {g : ι → DNS.Stack} {o : ι → Mem ℕ} {r : ι → Mem Index.Receipt}
    {B : ι → Pack F} {p : ι → Mem (ℕ × ℕ)} {e : ι → Mem DNS.Stack} {n : ι → ℕ}
    {M : ι → Mem (Wires.Principal F)} {a : ι → Mem ℕ} {L : ι → Grid F}
    {Y : ι → Mem (Tip F)}

variable (v : Paid F x B t) (b : Budget t)
    (h₁ : ∀ i, ((high (B i) - low (B i) : ℕ) : ℝ) ≤ t i)
    (h₂ : ∀ i, (size (B i) : ℝ) ≤ t i)
    (m : Paid F x g t) (h : ∀ i, ((g i).1:ℝ) ≤ t i)
    (c : Paid F x o t) (d : ∀ i, Cold (g i) (o i)) (z : Paid F x r t)


variable {P : ι → Leads F} {Z : ι → Wires.Flagged F}


theorem paid_enclose (q : Paid F x Z t) (s : Paid F x P t) (u : Budget t)
    (l₁ : ∀ i, ((Wires.complete (Z i).1).1.1:ℝ) ≤ t i)
    (l₂ : ∀ i, ((Wires.restricted (Z i).1).1.1:ℝ) ≤ t i)
    (l₃ : ∀ i, ((Wires.plain (Z i)).1.1:ℝ) ≤ t i)
    (l₄ : ∀ i, ((Wires.dense (Z i)).1.1:ℝ) ≤ t i) :
    Paid F x (fun i => enclose (P i) (Z i)) t := by
  have a := paid_joined s.fst q.fst.fst.fst.fst u l₁
  have b := paid_joined s.snd q.fst.fst.snd u l₂
  have c := paid_joined s.fst q.snd.fst.fst.fst u l₃
  have d := paid_joined s.snd q.snd.fst.fst.snd u l₄
  exact (((a.pair q.fst.fst.fst.snd).pair b).pair q.fst.snd).pair
    (((c.pair d).pair q.snd.fst.snd).pair q.snd.snd)

end NR15.Root.Loom
