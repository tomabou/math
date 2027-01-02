import NR15.Flag.JournalLocalPay
import NR15.Flag.StaticCostRun

/-! Static replay of the block timing rule. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}
open scoped Classical
variable {e : Bool} {x : Book F} {r q : ℕ} {mass : ℕ → ℕ} {G : Grid F}
variable {X : Type}
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.RangeCheck Numerical
variable {Q : Query F} {J : Ids}

def pack (a : Local F (Mem (Query F))) : Journal.Box F :=
  (a.1.1.1 (visit (depth a.2.1) a.1.1.2 a.1.2),probes a.2.1,a.2.2)
def answer : Program F (Mem (Query F)) := fun a =>
  let t := Journal.respond (pack a) a.1.1.2
  (t.1.1,t.2)

abbrev Plan (F : Type) := Start F (Mem (Query F))

def duty (x : Book F) (y : Mem (Query F)) (t : ℕ) :=
  (probes x).1 * Query.charge (y t) + 1
def small (a : Plan F) (q : ℕ) :=
  duty a.2.1 a.1.1 (visit (depth a.2.1) a.1.2 q)
def execute (a : Plan F) := (run answer a).2
def budget (δ : ℝ) (a : Plan F) (r : ℕ) :=
  allowanceAll δ a r (small a)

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
  have p := ((show Fixed F g by unfold g; circuit).paid _ (fun i => minimum _ _)).seq
    (Journal.paid_respond (a:=fun i => g (ask answer (a i) (q i)))
      (fun i => (actual (a i) (q i)).le))
  exact p.fst.fst.pair p.snd

theorem paid_execute {a : ι → Plan F} {R : ι → ℕ} 
    (d : 0 < δ) (u : ∀ i, Permit (a i).2.1 (R i)) :
    Paid F a (execute ∘ a) (fun i => budget δ (a i) (R i)) :=
  (paid_run d u (U:=fun i => small (a i)) (fun i q _ => minimum (a i) q)
    (paid_answer (a:=fun j : Tick (fun i => depth (a i).2.1) => a j.1) (q:=fun j => j.2.val))).snd

end NR15.Flag.Static

