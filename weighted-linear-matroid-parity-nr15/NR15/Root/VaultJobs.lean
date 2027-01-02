import NR15.Root.VaultForming

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Vault
open NR53 NR15.Run Finset NR15.Root.Port
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.RangeCheck NR53.Skew Matrix Schur
variable {F : Type} [Field F] [DecidableEq F] {J : Type} {X : Type}
    {ε : ℝ} {x : J → X} {T : J → ℝ} {D : J → Factors F} {s t : J → Stack}
    {m n q : J → ℕ} {z : J → Product F}

abbrev Ask (F : Type) := Factors F × Stack × Stack
abbrev Make (F : Type) := Factors F × Stack × ℕ
abbrev Add (F : Type) := (Factors F × ℕ × ℕ) × Product F

def See (F : Type) [Field F] (ε : ℝ) : Row (Ask F) (Grid F) :=
  fun x y t => 0 < x.2.1.1 ∧ x.2.1.1 ≤ x.2.2.1 ∧
    sampling ε x.2.1.1 (width x.1) x.2.2.1 ≤ t ∧ y = sample x.1 x.2.1 x.2.2

def Compute (F : Type) [Field F] [DecidableEq F] (ε : ℝ) : Row (Make F) (Product F) :=
  fun x y t => 0 < x.2.1.1 ∧ x.2.1.1 ≤ x.2.2 ∧
    forming ε x.2.1.1 (width x.1) x.2.2 ≤ t ∧ y = build x.1 x.2.1 x.2.2

theorem bill_see (u : 0 < ε) : Bill F (See F ε) := by
  apply Bill.uniform
  intro J a b T w
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  exact (pay_sample u (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2.1)
    y.fst y.snd.fst y.snd.snd).congr fun i => (w i).2.2.2.symm

theorem bill_build (u : 0 < ε) : Bill F (Compute F ε) := by
  apply Bill.uniform
  intro J a b T w
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  exact (pay_build u (fun i => (w i).1) (fun i => (w i).2.1) (fun i => (w i).2.2.1)
    y.fst y.snd.fst y.snd.snd).congr fun i => (w i).2.2.2.symm

def ask (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) : Job F (Ask F) (Grid F) :=
  Partition.job (bill_see u)

def make (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) : Job F (Make F) (Product F) :=
  Partition.job (bill_build u)

theorem quick_rect {m n r : X → ℕ} {f : X → ℕ → ℕ → F}
    (hm : Fixed F m) (hn : Fixed F n)
    (hf : Fixed F (fun x : (X × ℕ) × ℕ => f x.1.1 x.1.2 x.2))
    (b : ∀ x, (m x+1)*(n x+1) ≤ r x) :
    Quick F r (fun x => rectangle (m x) (n x) (f x)) := by
  apply hm.payRect hn hf _ (Quick.unit _)
  intro a
  have h := b a
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h
  exact_mod_cast (show m a ≤ r a+1 ∧ n a ≤ r a+1 ∧ m a*n a ≤ r a+1 by omega)

def expense (x : Add F) := (x.1.2.1 + 1) * (width x.1.1 + x.1.2.2 + 1)

theorem quick_join : Quick F expense
    (fun x : Add F => joinAt x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  unfold joinAt
  apply Quick.pair
  · exact Quick.fixed _ (by circuit)
  apply Quick.pair
  · exact quick_rect (by circuit) (by circuit) (by circuit) (fun _ => le_rfl)
  exact quick_rect (by circuit) (by circuit) (by circuit)
    (fun _ => le_of_eq (Nat.mul_comm _ _))

def append (F : Type) [Field F] [DecidableEq F] :
    Job F (Add F) (Factors F) := Job.fast _ _ quick_join

end NR15.Root.Vault
