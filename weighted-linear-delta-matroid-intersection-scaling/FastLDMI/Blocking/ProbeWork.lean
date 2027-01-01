import FastLDMI.Blocking.ChooseCode

namespace FastLDMI.Blocking.Root.Probe
open MM Term

variable {K : Type} [Field K] [DecidableEq K] {m n k : ℕ}

theorem first_work : (firstTest (K := K) (m := m)).work = 44 := rfl

theorem second_work : (secondTest (K := K) (m := m)).work = 85 := rfl

theorem third_work : (thirdTest (K := K) (m := m)).work = 88 := rfl

theorem winner_work : (decidePair (K := K) (m := m)).work = 150 := rfl

theorem join_work : (joinCode (K := K) (m := m)).work = 4 + m*54 := by
  simp only [joinCode,tab,up,select,neq,Term.get,work,pipe,pair,left,right,fst,snd,Atom.work,
    Code.work,loopCost,Nat.reduceAdd]
  ring

theorem build_work : (build (K := K) (m := m) (n := n) (k := k)).work = 4 + m*59 + m*k*106 := by
  simp only [build,Buffer.read,tab,up,sum,mul,sub,cell,Term.get,work,pipe,pair,left,right,fst,snd,
    Atom.work,Code.work,loopCost,Nat.reduceAdd]
  ring

end FastLDMI.Blocking.Root.Probe
