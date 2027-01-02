import NR15.Root.Folders
import NR15.Root.PaidPrizes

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

include v b h₂

theorem paid_labels (q : Paid F x e t)
    (s : ∀ i, Sizes (B i) (e i) (n i))
    (l : ∀ i, ((size (B i)*(n i+1) : ℕ):ℝ) ≤ t i) :
    Paid F x (fun i => labels (B i) (e i) (size (B i))) t := by
  apply (v.pair q).seq
  let N := fun i => size (B i)
  let u := fun i => ((n i : ℝ)+1)
  have hu : Budget u := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h : ∀ i, N i * u i ≤ (1:ℕ)*t i := by
    intro i
    simpa [u,N] using l i
  have f := Fixed.var (F:=F) (X:=Pack F × Mem DNS.Stack)
  refine Paid.loop (n:=N) (s:=fun i => labels (B i) (e i)) b hu 1 h
    ((f.fst.seq (show Fixed F size by circuit)).paid _ b)
    ((show Fixed F (fun _ : Pack F × Mem DNS.Stack => fun _ : ℕ => DNS.Stack.zero)
      by circuit).paid _ b) ?_
  let A := fun j : Tick N => (e j.1,(sheet (B j.1) j.2.val).2)
  have d : Budget (fun j : Tick N => u j.1) := fun _ => hu _
  have p := paid_line (F:=F) (A:=A) d <| fun j => le_trans
    (by exact_mod_cast s j.1 j.2.val j.2.isLt)
    (show (n j.1:ℝ) ≤ u j.1 from le_add_of_nonneg_right zero_le_one)
  let K := ((Pack F × Mem DNS.Stack) × ℕ) × Mem DNS.Stack
  have y := Fixed.var (F:=F) (X:=K)
  have r := show Fixed F (fun j : K => (j.1.1.2,(sheet j.1.1.1 j.1.2).2)) by
    unfold K; circuit
  exact (((y.snd.pair y.fst.snd).paid _ d).pair ((r.paid _ d).seq p)).thenFixed
    (show Fixed F (fun j : (Mem DNS.Stack × ℕ) × DNS.Stack => store j.1.1 j.1.2 j.2)
      by circuit) d

end NR15.Root.Loom
