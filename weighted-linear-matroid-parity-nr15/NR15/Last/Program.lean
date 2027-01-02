import NR15.Last.Step

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Last

open NR53 NR53.Skew NR15.Root.Index NR15.Root.DNS Finset
variable {F : Type} [Field F] [DecidableEq F]
  {n m k u w t l d R G : ℕ} {X Y A : Grid F} {s z : Stack} {y : Answer}
  {P Q S T : Finset ℕ} {J : Type} [Fintype J] {j : J → ℕ} {c : J → F}
variable {I : Type*} {β : Type} {a : I → Grid F} {b r : I → Stack} {g : I → ℕ} {fee : I → ℝ}

def answer (x : Request F) := finish x.1.1 x.1.2.1 x.1.2.2 x.2
def budget (x : Request F) := (calls x.1.2.1 x.2:ℝ) * cost x.1.2.2 x.2

theorem pay_answer (x : I → Request F) :
    Paid F x (answer ∘ x) (budget ∘ x) := by
  let n := fun i => calls (x i).1.2.1 (x i).2
  let c := fun i => cost (x i).1.2.2 (x i).2
  let s := fun i => history (x i).1.1 (x i).1.2.1 (x i).1.2.2 (x i).2
  have h : Budget c := fun _ => one _ _
  have v : Budget (budget ∘ x) := (Budget.of_nat (n:=n) (fun _ => Nat.succ_pos _)).mul h
  have t := Fixed.var (F:=F) (X:=Request F)
  have e := (t.fst.snd.fst.fst.quot (t.snd.inc (.num 1))).inc (.num 1)
  have z := Fixed.num (F:=F) (X:=Request F) 0
  exact Paid.loop (n:=n) (s:=s) v h 1 (fun _ => by simp [budget,c,n])
    (e.paid x v) (((z.pair z.empty).pair z.empty).paid x v)
    (pay_step (fun j : Tick n => ((x j.1,j.2.val),s j.1 j.2.val))
      (fun _ => history_size _ _ _ _ _))

def program (F : Type) [Field F] [DecidableEq F] : Root.Index.Job F (Request F) Answer where
  Runs x y n := y = answer x ∧ 0 < n ∧ budget x ≤ n
  pos w := w.2.1
  mono w v := ⟨w.1,w.2.1.trans_le v,w.2.2.trans (Nat.cast_le.mpr v)⟩
  pay := by
    apply Run.Bill.uniform
    intro K a b T w
    choose n p v using w
    exact ((pay_answer a).mono (fun i => (p i).2.2.trans (v i))).congr fun i => (p i).1.symm


end NR15.Last
