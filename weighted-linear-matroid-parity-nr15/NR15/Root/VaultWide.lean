import NR15.Root.VaultClear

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

abbrev Wide (F : Type) := ℕ × Ask F

def Across (F : Type) [Field F] (ε : ℝ) : Row (Wide F) (Grid F) := fun x y t =>
  ∃ (G : ℕ) (q p : ℝ), Short.Full x.1 G (width x.2.1) q p ∧ x.2.2.1.1 ≤ x.1 ∧
    Short.fee .factor x.1 G x.2.2.2.1 x.1 p ε ≤ t ∧ y = sample x.2.1 x.2.2.1 x.2.2.2

theorem bill_wide (u : 0 < ε) : Bill F (Across F ε) := by
  apply Bill.uniform
  intro J a b T w
  choose G q p g v y z using w
  have d := Paid.input (F:=F) (a:=a) (T:=T)
  have t := d.snd.snd
  have x := d.snd.fst
  obtain ⟨h,_⟩ := Short.full_shape u g y v
  exact (Query.pay_wide h d.fst t.fst.fst d.fst t.snd.fst x.fst.fst x.fst.snd
    x.snd.fst x.snd.snd t.fst.snd t.snd.snd).congr (fun i => (z i).symm)

def wide (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) : Job F (Wide F) (Grid F) :=
  Partition.job (bill_wide u)

abbrev Push (F : Type) := (ℕ × Bool) × Wide F

def unpack (F : Type) [Field F] [DecidableEq F] (u : 0 < ε) :
    Job F (Push F) (Factors F) :=
  let h : Job F (Push F) (Grid F) := Job.toggle (fun x => x.1.2) (by circuit)
    ((Job.step Prod.snd (by circuit)).seq (wide F u))
    ((Job.step (fun x => x.2.2) (by circuit)).seq (ask F u))
  ((Job.step (fun x : Push F =>
    (x,(x.1,x.2.1,x.2.2.1,pad x.2.2.2.1,pad x.2.2.2.2))) (by circuit)).seq <|
      (h.along Prod.snd (by circuit)).seq <|
        ((expand F).along (fun x => ((x.1.1.2.2.2.1,x.1.1.2.2.2.2),x.2)) (by circuit)).seq <|
          (Job.step (fun x => (x.1.1.1.1.1,x.2)) (by circuit)).seq (stamp F))

def dumped (n : ℕ) (D : Factors F) (s t : Stack) :=
  nil (patch n (release D s t))

end NR15.Root.Vault
