import NR15.Flag.JournalCorrect
import NR15.Flag.DebtExecute

/-! A local condition on a single stage and a single external
probe. The target memory is unrestricted on the ordinary copies.
Every exceptional wire sees the correct input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.RangeCheck Numerical
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {t n i j k l o m r s q : ℕ} {z : Meta F} {w : Mem ℕ} {live₀ : ℕ → Prop}
    {G H : Mem F} {Q : Query F} {b : Bool}
    {a : Plan F} {x : Book F} {T : ℕ → Grid F}


def rateAt (z : Meta F) (n : ℕ) (j : ℕ) (Q : Query F) (m : Mem F) :=
  Lane.delta z n 0 j (Wires.evaluate (Query.plan Q).1 m) (m (Query.origin Q))

def Effect (z : Meta F) (n : ℕ) (w : Mem ℕ) (live₀ : ℕ → Prop)
    (Q : Query F) (b : Bool) (G H : Mem F) :=
  ∀ m : Mem F, (∀ i, ¬live₀ i → m i = G i) →
    (∀ i, live₀ i → G i + signed b (rateAt z n (w i) Q m) = H i) ∧
    (∀ i, changedRow Q m b i = if live₀ i then m i else H i)

def Each (a : Plan F) (T : ℕ → Grid F) :=
  ∀ q < depth a.2.1, ∀ l < (probes a.2.1).1,
    let j := (probes a.2.1).2 l
    let x := a.2.1
    let t := visit (depth x) a.1.2 q
    Effect (record x t).1 (exponent x) (key x t) (fun i => live x i t)
      (a.1.1 t) a.1.2 (T q j) (T (q+1) j)

theorem Effect.same (h : Effect z n w live₀ Q b G H)
    (g : live₀ i) (m : Mem F) (u : ∀ j, ¬live₀ j → m j = G j) :
    rateAt z n (w i) Q m = rateAt z n (w i) Q G := by
  have r := add_left_cancel ((h m u).1 _ g |>.trans
    ((h G (fun _ _ => rfl)).1 _ g).symm)
  cases b <;> simpa [signed] using r

def expected (a : Plan F) (T : ℕ → Grid F) : Answers F :=
  fun t =>
    let q := visit (depth a.2.1) a.1.2 t
    (fun j => Wires.evaluate (Query.plan (a.1.1 t)).1 (T q j),
      fun j => T q j (Query.origin (a.1.1 t)))

def physical (a : Plan F) (T : ℕ → Grid F) := fill a.2.1 (expected a T)

theorem done_at (h : q < depth a.2.1) :
    let t := visit (depth a.2.1) a.1.2 q
    step (physical a T) t i j =
      rateAt (record a.2.1 t).1 (exponent a.2.1) (key a.2.1 t i) (a.1.1 t) (T q j) := by
  simp only [step,rateAt,physical,fill,record,expected,visit_visit h]
  rfl

end NR15.Flag.Journal

