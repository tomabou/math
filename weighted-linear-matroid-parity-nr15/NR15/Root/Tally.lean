import NR15.Root.Diary

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Loom
open NR53 NR15.Run Finset NR15.Root.Flag Flag.Symbol Flag.Symbol.Sheet
open NR15.Root.Index (Job)
open NR15.Root.Flag.Wires (evaluate write)

variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {X D R V S T : Finset ℕ} {i j k l a b c m n p q r h : ℕ} {d u z : Bool}
    {x y w : Sheet F} {J : Net.Plan} {L M H : Log F} {t : Tag F}
    {v : ℕ → I → F} {g : I → F} {χ : I → Bool} {price : I → ℤ} {η : ℕ → Finset I}
    {C C' : Wires.Code F} {o : Wires.Gate F} {mem : Mem F}

variable {P P' : Cable} {s s' : Program F}

variable {line : ℕ → Bool × ℤ} {shade : I → Bool × ℤ} {tags : Mem (Tag F)}

variable {keep : Mem Bool} {e : Hint F} {logs : Mem (Index.Message F)}

variable {B : Pack F} {z₀ y₀ : Sheet F} {θ ψ : ℕ → F} {J₁ J₂ : Net.Plan}
  {k₀ : I} {v₀ : Index.Receipt}

open NR15.Flag.Ordered.TF (Primary emitted priorSpan)
variable {K : Matrix I I F} {f : I → F} {owner : I → I} {ρ : I → ℕ} {heavy : I → Prop}
    {P₁ Q₁ : Log F} {τ : Tip F}

open NR53.Skew

variable {history : Mem Index.Receipt} {A₀ : ℕ → Sheet F} {U₀ : ℕ → Log F}
    {order : Mem (ℕ × ℕ)} {r₀ : ℕ → ℕ}

def diffNames (e : Index.Receipt) := e.1.2.1-e.1.1.1
def diffLines (e : Index.Receipt) := e.1.2.2-e.1.1.2
def debit (e : Index.Receipt) := diffNames e + diffLines e

abbrev Day (F : Type) := Pack F × Index.Receipt × ℕ
def cost (a : Day F) := debit a.2.1
def computeDay (a : Day F) := measure a.1 a.2.1 a.2.2
def prepareDay (a : Day F) (j : ℕ) :=
  struck (nodes a.1) j a.2.1.1.1.1 (diffNames a.2.1)

theorem quick_put {f : Day F → ℕ} (e : Fixed F f) :
    Quick F cost (fun a => prepareDay a (f a)) := by
  let z := fun w : ((Day F × ℕ) × Mem F) =>
    let i := w.1.1.2.1.1.1.1+w.1.2
    store w.2 i (route w.2 (nodes w.1.1.1 i))
  have u : Fixed F (delta F) := by circuit
  exact DNS.payScan (n:=fun a => diffNames a.2.1) (by circuit) (e.seq u)
    (show Fixed F z by unfold z; simp only [route,smul_eq_mul]; circuit) (Quick.unit cost) (by
      intro i; simp only [cost,debit,Nat.cast_add]; linarith [Nat.cast_nonneg (α:=ℝ) (diffLines i.2.1)])

theorem quick_calc : Quick F cost (computeDay (F:=F)) := by
  let z := fun w : (((Day F × Mem F × Mem F) × ℕ) × Tip F) =>
    pick (sheet w.1.1.1.1) w.1.1.2.1 w.1.1.2.2
      (w.1.1.1.2.1.1.1.2+w.1.2) w.2
  have a := quick_put (F:=F) (f:=fun e => e.2.2) (by circuit)
  have b := quick_put (F:=F) (f:=fun e => e.2.1.2.1) (by circuit)
  exact (Paid.input.pair (Paid.pair a b)).seq <|
    DNS.payScan (n:=fun a => diffLines a.1.2.1) (s:=fun _ => (0,0))
      (by circuit) (by circuit) (show Fixed F z by unfold z; simp only [pick,route,smul_eq_mul]; circuit)
      (Quick.unit cost) (by
        intro i; simp only [cost,debit,Nat.cast_add]
        linarith [Nat.cast_nonneg (α:=ℝ) (diffNames i.2.1)])

abbrev Ledger (F : Type) := Pack F × Mem Index.Receipt × Mem (ℕ × ℕ)
abbrev Calendar (F : Type) := (Ledger F × ℕ) × Mem (Tip F)
def readDay (u : Calendar F) : Day F :=
  (u.1.1.1,u.1.1.2.1 u.1.2,(u.1.1.2.2 u.1.2).2)
def memo (u : Calendar F × Tip F) : Mem (Tip F) := store u.1.2 u.1.1.2 u.2
def tally (F : Type) [Field F] [DecidableEq F] : Job.Body F (Ledger F) (Mem (Tip F)) :=
  ((Job.fast cost computeDay quick_calc).along readDay (by circuit)).seq (Job.step memo (by circuit))

def tips (m : Ledger F) (i : ℕ) := measure m.1 (m.2.1 i) (m.2.2 i).2
def page (m : Ledger F) := scan (fun _ => (0,0)) (fun i u => store u i (tips m i))

theorem page_get {m : Ledger F} (e : i < k) : page m k i = tips m i := by
  induction k with
  | zero => omega
  | succ k ih =>
    change store (page m k) k _ i = _
    by_cases t : i = k
    · subst i; exact store_same .. 
    rw [store_other _ _ t,ih (by omega)]

end NR15.Root.Loom
