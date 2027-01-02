import NR15.Root.Cold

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

include m b h

theorem paid_locks (w : Paid F x M t) :
    Paid F x (fun i => lock (g i) (M i) (g i).1) t := by
  let f := fun w : ((DNS.Stack × Mem (Wires.Principal F)) × ℕ) × Masking =>
    let i := w.1.1.1.2 w.1.2
    bar (w.1.1.2 i) i w.2
  exact (m.pair w).seq <| DNS.payScan (n:=fun u => u.1.1)
    (s:=fun _ => (all,DNS.Book.zero)) (by circuit) (by circuit)
    (show Fixed F f by unfold f; circuit) b h

include c d z
theorem paid_formula (u : Paid F x a t) (l : Paid F x L t) :
    Paid F x (fun i => formula (r i) (o i) (a i) (L i)) t := by
  let f := fun w : Mem Index.Receipt × ℕ => (w.1 w.2).2.1
  let y := fun w : (Mem Index.Receipt × Mem ℕ) × ℕ => w.1.2 (w.1.1 w.2).2.1
  have p := pay_cold m c z (show Fixed F f by unfold f; circuit) b h d
  have q := pay_cold m c (z.pair u) (show Fixed F y by unfold y; circuit) b h d
  exact l.pair (p.pair q)

include v h₁
theorem paid_badge (u : Paid F x Y t) :
    Paid F x (fun i => badge (names (B i)) (r i) (o i) (Y i)) t := by
  let f := fun w : (Cable × Mem Index.Receipt × Mem (Tip F)) × ℕ =>
    let a := w.1.2.1 w.2
    let y := w.1.2.2 w.2
    (a.2.2,y.1,(w.1.1 a.2.1).1,y.2)
  exact pay_cold m c ((paid_names v b h₁).pair (z.pair u))
    (show Fixed F f by unfold f; circuit) b h d

include h₂
omit c d z in
theorem paid_medals (w : Paid F x M t) (l : Paid F x e t) :
    Paid F x (fun i => medals (B i) (g i) (M i) (e i)) t := by
  have q := paid_locks b m h w
  have q' := q.fst
  have y := paid_code v b h₁ h₂ false q'
  have y' := paid_code v b h₁ h₂ true q'
  let f := fun w : ((Pack F × Mem Bool) × ℕ) × DNS.Book =>
    if w.1.1.2 w.1.2 then DNS.Book.push w.2 w.1.2 else w.2
  have o := (v.pair q').seq (DNS.payScan (n:=fun s => size s.1)
    (s:=fun _ => DNS.Book.zero) (by circuit) (by circuit)
    (show Fixed F f by unfold f; circuit) b h₂)
  exact (paid_publish v b h₁ h₂).pair
    (((y.pair y').pair (w.pair (q.snd.fst.pair o.fst))).pair l)

end NR15.Root.Loom
