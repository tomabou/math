import FastLDMI.Blocking.ProbeRun
import FastLDMI.Blocking.Visits

/-! Recompute the live-bit array by resuming every cursor. -/

namespace FastLDMI.Blocking.Root
open MM

abbrev Tails (m n : ℕ) := Fin n → List (Fin m)

def credit {m n} (t : Tails m n) := ∑ j, (t j).length

namespace Refresh
open Term
variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ}

def test : Term K ((Buffer K m n k × Flags m × Fin n) × Fin m) Bool :=
  (fst.right.left.get snd).both (Buffer.read fst.left snd fst.right.right).nz

theorem test_val (b : Buffer K m n k) (live : Flags m) (j : Fin n) (u : Fin m) :
    test.val ((b,live,j),u) = decide (live u ∧ Buffer.value b u j ≠ 0) := by
  simp [test,both,nz,Buffer.read_val,Term.get,fst,snd,left,right,pipe]

theorem test_work : (test (K := K) (m := m) (n := n) (k := k)).work = 43+k*53 := by
  simp only [test,Buffer.read,both,nz,Term.get,cell,mul,sub,sum,pipe,pair,fst,snd,left,right,up,
    work,Atom.work,Code.work,Nat.reduceAdd,loopCost]
  ring

def flags : Term K (Tails m n) (Flags n) := tab (fst.get snd).has

theorem flags_val (t : Tails m n) (j : Fin n) :
    (flags (K := K)).val t j = ! (t j).isEmpty := rfl

theorem flags_work : (flags (K := K) (m := m) (n := n)).work = 4+n*12 := by
  simp only [flags,tab,has,Term.get,pair,fst,snd,work,Atom.work,Code.work,Nat.reduceAdd,loopCost]
  ring

def scan (b : Buffer K m n k) (live : Flags m) (t : Tails m n) (j : Fin n) :
    Result (List (Fin m)) :=
  let x := test.scan (b,live,j) (t j)
  ⟨x.value,4+1+x.cost+1⟩

theorem scan_val (b : Buffer K m n k) (live : Flags m) (t : Tails m n) (j : Fin n) :
    (scan b live t j).value = resume live (Buffer.value b) j (t j) := by
  unfold scan
  generalize t j = xs
  induction xs with
  | nil => rfl
  | cons u xs ih =>
    simp only [Term.scan,run_eq,test_val,decide_eq_true_eq,resume] at *
    split
    · rfl
    · exact ih

def run (b : Buffer K m n k) (live : Flags m) (t : Tails m n) :
    Result (Tails m n × Flags n) :=
  let r := tabulate (Bound.given n) (scan b live t)
  let y := (flags (K := K)).run r.value
  ⟨(r.value,y.value),1+r.cost+1+y.cost+2⟩

theorem tails_val (b : Buffer K m n k) (live : Flags m) (t : Tails m n) (j : Fin n) :
    (run b live t).value.1 j = resume live (Buffer.value b) j (t j) := by
  rw [run,tabulate_vary]
  exact scan_val _ _ _ _

theorem live_val (b : Buffer K m n k) (live : Flags m) (t : Tails m n) (j : Fin n) :
    (run b live t).value.2 j = ! ((run b live t).value.1 j).isEmpty := by
  simp only [run,run_eq,flags_val]

theorem credit_le (b : Buffer K m n k) (live : Flags m) (t : Tails m n) :
    credit (run b live t).value.1 ≤ credit t := by
  apply Finset.sum_le_sum
  intro j _
  rw [tails_val]
  exact resume_length

end Refresh
end FastLDMI.Blocking.Root
