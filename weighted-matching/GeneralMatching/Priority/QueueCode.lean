import GeneralMatching.Priority.Revise

/-! 予約の比較、取得と変更。二分木の各段の比較と再構築は Trie.P.set が計上する。 -/
namespace GM.Priority.P
open WM WM.Machine WM.Machine.Code Search Owner
noncomputable section

variable {α : Type}

def earlier : Code ℝ (@Priority.earlier α) := arg.fst.fst.binary arg.snd.fst .le

def best : Code ℝ (fun x : Option (Offer α) × Option (Offer α) => Priority.best x.1 x.2) :=
  Trie.P.better earlier

def put : Code ℝ (fun x : ℕ × Queue α × ℕ × Option (Offer α) =>
    Priority.put x.1 x.2.1 x.2.2.1 x.2.2.2) := Trie.P.set (Trie.P.better earlier)

def row : Code ℝ (fun x : ℕ × Sheet × ℕ => Priority.row x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary (atom .empty) .getD

def low : Code ℝ (fun x : ℕ × Sheet × ℕ => Priority.low x.1 x.2.1 x.2.2) :=
  row.seq Trie.P.summary

def entry : Code ℝ (fun x : ℕ × Sheet × ℕ × ℕ => Priority.entry x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let q := (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq row
  (arg.fst.pair (q.pair arg.snd.snd.snd)).seq Trie.P.get

def save : Code ℝ (fun x : ℕ × Sheet × ℕ × Queue ℕ =>
    Priority.save x.1 x.2.1 x.2.2.1 x.2.2.2) := Trie.P.store

def write : Code ℝ (fun x : ℕ × Sheet × ℕ × ℕ × Option Bid =>
    Priority.write x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let n := arg.fst
  let v := arg.snd.snd.fst
  let q := (n.pair (arg.snd.fst.pair v)).seq row
  let a := (n.pair (q.pair arg.snd.snd.snd)).seq put
  (n.pair (arg.snd.fst.pair (v.pair a))).seq save

theorem earlier_time (x : Offer α × Offer α) : earlier.time x ≤ 13 := by
  unfold earlier; scalar_time; omega

theorem best_time (x y : Option (Offer α)) : best.time (x,y) ≤ 48 :=
  Trie.P.better_time earlier earlier_time _

theorem put_time (n i : ℕ) (q : Queue α) (x : Option (Offer α)) :
    put.time (n,q,i,x) ≤ 268*n+65 :=
  Trie.P.replace_time earlier earlier_time n i q x

theorem row_time (n : ℕ) (b : Sheet) (v : ℕ) : row.time (n,b,v) ≤ 151*n+50 := by
  have := Trie.P.get_time (W:=ℝ) n v b
  unfold row; scalar_time; omega

theorem low_time (n : ℕ) (b : Sheet) (v : ℕ) : low.time (n,b,v) ≤ 151*n+65 := by
  have := row_time n b v
  have := Trie.P.summary_time (W:=ℝ) (Priority.row n b v)
  unfold low; scalar_time; omega

theorem entry_time (n : ℕ) (b : Sheet) (v u : ℕ) : entry.time (n,b,v,u) ≤ 302*n+130 := by
  have := row_time n b v
  have := Trie.P.get_time (W:=ℝ) n u (Priority.row n b v)
  unfold entry; scalar_time; omega

theorem save_time (n : ℕ) (b : Sheet) (v : ℕ) (s : Queue ℕ) :
    save.time (n,b,v,s) ≤ 231*n+105 := by
  have := Trie.P.store_time n b v s
  unfold save; omega

theorem write_time (n : ℕ) (b : Sheet) (v u : ℕ) (o : Option Bid) :
    write.time (n,b,v,u,o) ≤ 650*n+285 := by
  have := row_time n b v
  have := put_time n u (Priority.row n b v) o
  have := save_time n b v (Priority.put n (Priority.row n b v) u o)
  unfold write; scalar_time; omega

end
end GM.Priority.P

