import GeneralMatching.Data.PassCode

/-! 二成分の算術・比較。第一成分が等しい場合だけ第二成分で順序を決める。 -/
namespace GM
open WM
noncomputable section

def coin (n : ℕ) (b : Bank) (i : ℕ) := Trie.price n b i

end
end GM

namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section


def nilMoney {A : Type} : Code ℝ (fun _ : A => (0:Money)) := Directed.PairCode.zero
def addMoney : Code ℝ (fun x : Money × Money => x.1 + x.2) := Directed.PairCode.add
def subMoney : Code ℝ (fun x : Money × Money => x.1 - x.2) := Directed.PairCode.sub

def coin : Code ℝ (fun x : ℕ × Bank × ℕ => GM.coin x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary nilMoney .getD

def leMoney : Code ℝ (fun x : Money × Money => decide (x.1 ≤ x.2)) :=
  let a : Code ℝ (fun x : Money × Money => (ofLex x.1).1) := arg.fst.fst
  let b : Code ℝ (fun x : Money × Money => (ofLex x.2).1) := arg.snd.fst
  let c : Code ℝ (fun x : Money × Money => (ofLex x.1).2) := arg.fst.snd
  let d : Code ℝ (fun x : Money × Money => (ofLex x.2).2) := arg.snd.snd
  ((a.binary b .le).binary (((b.binary a .le).unary .negB).binary (c.binary d .le) .orB)
    .andB).castFun (by
      intro x
      rw [Bool.eq_iff_iff]
      simp [Prod.Lex.le_iff]
      constructor
      · rintro ⟨le,h|h⟩
        · exact .inl h
        · exact le.lt_or_eq.imp_right fun e => ⟨e,h⟩
      · rintro (h|⟨e,h⟩)
        · exact ⟨h.le,.inl h⟩
        · exact ⟨e.le,.inr h⟩)

def eqMoney : Code ℝ (fun x : Money × Money => decide (x.1 = x.2)) :=
  (leMoney.binary ((arg.snd.pair arg.fst).seq leMoney) .andB).castFun
    (fun _ => by rw [Bool.eq_iff_iff]; simp [le_antisymm_iff])

def minMoney : Code ℝ (fun x : Money × Money => min x.1 x.2) :=
  (branch leMoney arg.fst arg.snd).castFun (fun _ => by simp [min_def])

def maxMoney : Code ℝ (fun x : Money × Money => max x.1 x.2) :=
  (branch leMoney arg.snd arg.fst).castFun (fun _ => by simp [max_def])

def firstMoney : Code ℝ (fun x : Money => firstPrice x) := arg.fst

theorem nilMoney_time {A : Type} (x : A) : nilMoney.time x ≤ 3 := Directed.PairCode.zero_time _
theorem addMoney_time (a b : Money) : addMoney.time (a,b) ≤ 30 := Directed.PairCode.add_time _ _
theorem subMoney_time (a b : Money) : subMoney.time (a,b) ≤ 30 := Directed.PairCode.sub_time _ _
theorem firstMoney_time (a : Money) : firstMoney.time a ≤ 4 := by unfold firstMoney; scalar_time; omega

theorem coin_time (n : ℕ) (s : Bank) (i : ℕ) : coin.time (n,s,i) ≤ 151*n+55 := by
  have := Trie.P.get_time (W:=ℝ) n i s
  have := nilMoney_time (n,s,i)
  unfold coin; scalar_time; omega

theorem leMoney_time (a b : Money) : leMoney.time (a,b) ≤ 65 := by
  unfold leMoney; rw [time_castFun]; scalar_time; omega

theorem eqMoney_time (a b : Money) : eqMoney.time (a,b) ≤ 155 := by
  have := leMoney_time a b
  have := leMoney_time b a
  unfold eqMoney; rw [time_castFun]; scalar_time; omega

theorem minMoney_time (a b : Money) : minMoney.time (a,b) ≤ 75 := by
  have := leMoney_time a b
  unfold minMoney; rw [time_castFun]; scalar_time; split <;> omega

theorem maxMoney_time (a b : Money) : maxMoney.time (a,b) ≤ 75 := by
  have := leMoney_time a b
  unfold maxMoney; rw [time_castFun]; scalar_time; split <;> omega

end
end GM.P

