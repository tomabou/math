import NR15.Root.Filter

/-! Exact sparse discrepancy test from two physical columns and
their explicitly stored nonzero lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run Finset
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {i j : I} {S T : Finset I} {e : I → ℕ}

abbrev Table (F : Type) := Grid F × Mem Stack
abbrev Check (F : Type) := Table F × ℕ × ℕ × F

def Table.Realizes (K : Matrix I I F) (e : I → ℕ) (m : Table F) (A : Finset I) :=
  (∀ i ∈ A, ∀ j, m.1 (e i) (e j) = K j i) ∧
    ∀ i ∈ A, Stack.Names e (m.2 (e i)) (hits K i)

def uneq (z : Check F) (k : ℕ) : Bool :=
  decide (z.1.1 z.2.2.1 k ≠ z.2.2.2 * z.1.1 z.2.1 k)

def shortlist (z : Check F) (a : ℕ) :=
  Stack.takeIf (uneq z) (z.1.2 a) (z.1.2 a).1

def fullscan (z : Check F) := Stack.cat (shortlist z z.2.1) (shortlist z z.2.2.1)

theorem length_fullscan (z : Check F) :
    (fullscan z).1 ≤ (z.1.2 z.2.1).1 + (z.1.2 z.2.2.1).1 := by
  rw [fullscan,Stack.cat_len]
  exact Nat.add_le_add (Stack.take_len ..) (Stack.take_len ..)

theorem Table.scan {m : Table F} {A : Finset I} (h : Realizes K e m A)
    (a : i ∈ A) (b : j ∈ A) (q : F) :
    Stack.Names e (fullscan (m,e i,e j,q)) (diff K i j q) := by
  let p := uneq (m,e i,e j,q)
  have u := ((h.2 _ a).take p).cat ((h.2 _ b).take p)
  have d : diff K i j q =
      (hits K i).filter (fun x => p (e x) = true) ∪
      (hits K j).filter (fun x => p (e x) = true) := by
    ext x
    simp [p,uneq,h.1 _ a,h.1 _ b]
    by_cases w : K x i = 0 <;> by_cases z : K x j = 0 <;> simp [w,z]
  rw [d]
  exact u

def Scan : Row (Check F) Stack :=
  fun z y t => y = fullscan z ∧ 1 ≤ t ∧ ((z.1.2 z.2.1).1:ℝ) ≤ t ∧
    ((z.1.2 z.2.2.1).1:ℝ) ≤ t

theorem pay_fullscan : Bill F (Scan (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  have bud : Budget T := fun i => (h i).2.1
  have f : Fixed F (fun z : Check F × ℕ => uneq z.1 z.2) := by circuit
  have p := Fixed.var (X:=Check F) (F:=F)
  have u := Stack.paid_take a (p.fst.snd.get p.snd.fst) f bud (fun i => (h i).2.2.1)
  have v := Stack.paid_take a (p.fst.snd.get p.snd.snd.fst) f bud (fun i => (h i).2.2.2)
  exact (u.pair v).seq (Stack.bill.paid fun i => ⟨(h i).1,bud i,
    (Nat.cast_le.mpr (Stack.take_len ..)).trans (h i).2.2.2⟩)

abbrev Low (F : Type) := (Table F × Mem ℕ) × ℕ × ℕ

def Low.pack (z : Low F) : Check F := (z.1.1,z.2.1,z.2.2,
  z.1.1.1 z.2.2 (z.1.2 z.2.1) / z.1.1.1 z.2.1 (z.1.2 z.2.1))

theorem Low.scan {m : Table F} {v : Mem ℕ} {A : Finset I} (h : Table.Realizes K e m A)
    (g : ∀ i ∈ A, Exposed K A i → ∃ x ∉ A, K x i ≠ 0 ∧ v (e i) = e x)
    (a : i ∈ A) (b : j ∈ A) (u : Exposed K A i) :
    ∃ D, (sparseTrial K L A).Compare i j true D ∧
      Stack.Names e (fullscan (pack ((m,v),e i,e j))) D := by
  obtain ⟨x,s,t,r⟩ := g _ a u
  refine ⟨_,sparse_good s t,?_⟩
  simp only [pack,r,h.1 _ a,h.1 _ b]
  exact Table.scan h a b _

theorem pay_low : Bill F (fun x : Low F => Scan (Low.pack x)) := by
  apply Bill.uniform
  intro I a b T h
  have g : Budget T := fun i => (h i).2.1
  exact ((show Fixed F Low.pack by circuit).paid a g).seq (pay_fullscan.paid h)

end NR15.Root.DNS
