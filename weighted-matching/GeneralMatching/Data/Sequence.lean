import GeneralMatching.Data.Build

/-! 入力順に番号を振る。乱数は各ビットから構成した後、表に格納する。 -/
namespace GM
open WM Finset
noncomputable section

def sequence {α : Type} (l : List α) := (List.range l.length).zip l

theorem sequence_length {α : Type} (l : List α) : (sequence l).length = l.length := by
  simp [sequence]

theorem Catalog.sequence {α : Type} {l : List α} {f : ℕ → α} {m : ℕ} (len : l.length = m)
    (eq : ∀ i, ∀ h : i < l.length, l[i] = f i) :
    Catalog (Finset.range m) (fun i => (i,f i)) (GM.sequence l) := by
  subst m
  refine ⟨List.range l.length,List.nodup_range,(Catalog.range _).indices.2,?_⟩
  apply List.ext_getElem (by simp [sequence_length])
  intro i hi hj
  simp only [GM.sequence,List.getElem_zip,List.getElem_map,List.getElem_range,eq]

namespace Coins
def bank (n : ℕ) (r : Row) : Reals := Trie.table n (sequence (read r))

variable {Q : Graph} {n : ℕ}

theorem bank_correct (x : Draw Q) (sm : 2*Q.n+Q.m ≤ 2^n) :
    RealizesAt n (bank n (row x)) (range (2*Q.n+Q.m)) (sample x) := by
  unfold bank; rw [read_correct]
  apply Catalog.table _ (Peel.Short.range sm)
  apply Catalog.sequence List.length_ofFn
  intro i hi
  rw [List.getElem_ofFn]
  exact (sample_at x _).symm

end Coins

end
end GM

namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section
def sequence {α : Type} : Code ℝ (@GM.sequence α) := Code.enum

theorem sequence_time {α : Type} (l : List α) : sequence.time l ≤ 140*l.length+45 := enum_time _

def noise : Code ℝ (fun x : ℕ × Coins.Row => Coins.bank x.1 x.2) :=
  (arg.fst.pair ((arg.snd.seq Coins.P.read).seq sequence)).seq Trie.P.table

theorem noise_time {Q : Graph} (x : Coins.Draw Q) (n : ℕ) :
    noise.time (n,Coins.row x) ≤ (231*n+60*Coins.digits Q+320)*(2*Q.n+Q.m)+75 := by
  have := Coins.P.read_time x
  have := sequence_time (Coins.read (Coins.row x))
  have := Trie.P.table_time (W:=ℝ) n (GM.sequence (Coins.read (Coins.row x)))
  unfold noise; scalar_time
  simp only [Nat.add_mul,sequence_length,Coins.read_correct,List.length_ofFn] at *
  omega

end
end GM.P

