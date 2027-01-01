import FastLDMI.Blocking.Patch
import Mathlib.Tactic.Linarith

/-! Exact counts by expanding the closed interpreter. -/

namespace FastLDMI.Blocking.Root.Buffer
open MM Term
variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ}

set_option maxHeartbeats 1400000 in
theorem insert_work :
    (insert (K := K) (m := m) (n := n) (k := k)).work = 
      129 + m*699 + m*k*953 + k*44 + k*n*110 + n*64 := by
  simp only [insert,attachCode,form,corner,read,determinant,work,Atom.work,Code.work,loopCost,
    pair,pipe,up,left,right,fst,snd,tab,sum,cell,Term.get,mul,sub,inv,
    front,Nat.reduceAdd]
  ring

theorem get_work :
    (get (K := K) (m := m) (n := n) (k := k)).work = 25 + k*49 := by
  simp only [get,read,work,pair,pipe,up,left,right,fst,snd,sub,mul,sum,cell,Term.get,
    Atom.work,Code.work,loopCost,Nat.reduceAdd]
  ring

theorem subtract_work :
    (subtract (K := K) (m := m) (n := n)).work = 4 + m*7 + m*n*41 := by
  simp only [subtract,work,pair,pipe,up,fst,snd,sub,tab,cell,Term.get,
    Atom.work,Code.work,loopCost,Nat.reduceAdd]
  ring

theorem insert_le :
    (insert (K := K) (m := m) (n := n) (k := k)).work ≤ 1000*(m+n+1)*(k+1) := by
  rw [insert_work]
  nlinarith

theorem get_le :
    (get (K := K) (m := m) (n := n) (k := k)).work ≤ 50*(k+1) := by
  rw [get_work]
  omega

theorem subtract_le :
    (subtract (K := K) (m := m) (n := n)).work ≤ 50*(m+1)*(n+1) := by
  rw [subtract_work]
  nlinarith

end FastLDMI.Blocking.Root.Buffer
