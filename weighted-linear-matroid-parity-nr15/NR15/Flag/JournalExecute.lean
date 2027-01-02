import NR15.Flag.JournalLocalPay

/-! Fully costed traversal, including the actual small circuits.
Input wire addresses are physical names. A sparse list suffices
for the residual outputs and all high-numbered probes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {X : Type}
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.RangeCheck Numerical
variable {Q : Query F} {J : Ids}

abbrev Plan (F : Type) := Start F (Mem (Query F))

def duty (x : Book F) (y : Mem (Query F)) (t : ℕ) :=
  (probes x).1 * Query.charge (y t) + 1
def small (a : Plan F) (q : ℕ) :=
  duty a.2.1 a.1.1 (visit (depth a.2.1) a.1.2 q)
def execute (a : Plan F) := (run answer a).2
def budget (δ : ℝ) (a : Plan F) (n r c : ℕ) (mass : ℕ → ℕ) :=
  allowanceAll δ a n r c mass (small a)

theorem minimum (a : Plan F) (q : ℕ) : 1 ≤ small a q :=
  Batch.floor (a.1.1 (visit (depth a.2.1) a.1.2 q),probes a.2.1,a.2.2)

theorem actual (a : Plan F) (q : ℕ) :
    Batch.charge (pack (ask answer a q)) = small a q := by
  obtain ⟨v,d⟩ := partial_log answer a q
  simp only [Batch.charge,pack,ask,d]
  rfl

theorem paid_answer {a : ι → Plan F} {q : ι → ℕ} :
    Paid F (fun i => ask answer (a i) (q i)) (fun i => answer (ask answer (a i) (q i)))
      (fun i => small (a i) (q i)) := by
  let g := fun z : Local F (Mem (Query F)) => (pack z,z.1.1.2)
  exact ((show Fixed F g by unfold g; circuit).paid _ (fun i => minimum _ _)).seq
    (paid_respond (fun i => (actual (a i) (q i)).le))

theorem paid_execute {a : ι → Plan F} {N R C : ι → ℕ} {M : ι → ℕ → ℕ}
    (d : 0 < δ) (u : ∀ i, Permit (a i).2.1 (N i) (R i) (C i) (M i)) :
    Paid F a (execute ∘ a) (fun i => budget δ (a i) (N i) (R i) (C i) (M i)) :=
  (paid_run d u (U:=fun i => small (a i)) (fun i q _ => minimum (a i) q)
    (paid_answer (a:=fun j : Tick (fun i => depth (a i).2.1) => a j.1) (q:=fun j => j.2.val))).snd

end NR15.Flag.Journal
