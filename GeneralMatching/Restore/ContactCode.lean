import GeneralMatching.Restore.Lift

/-! 辺表、所属、端点の照会と書き込み。 -/
namespace GM.Search.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def record : Code ℝ (fun x : ℕ × GM.Edges => Search.record x.1 x.2) := Trie.P.table

def load : Code ℝ (fun x : ℕ × Files × ℕ => Search.load x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary ((atom .zeroI).pair ((atom .zeroI).pair (atom .zero))) .getD

theorem record_time (n : ℕ) (l : GM.Edges) :
    record.time (n,l) ≤ (231*n+115)*l.length+15 := by
  have := Trie.P.table_time (W:=ℝ) n l
  unfold record; simp only [Nat.add_mul] at *; omega

theorem load_time (n : ℕ) (b : Files) (e : ℕ) : load.time (n,b,e) ≤ 151*n+60 := by
  have := Trie.P.get_time (W:=ℝ) n e b
  unfold load; scalar_time; omega

end
end GM.Search.P

namespace GM.Restore.P
open WM WM.Machine WM.Machine.Code Search Owner
noncomputable section

def port : Code ℝ (fun x : ℕ × Indices × ℕ => Restore.port x.1 x.2.1 x.2.2) :=
  Trie.P.get.binary (atom .zeroI) .getD
def setPort : Code ℝ (fun x : ℕ × Atlas × Indices × ℕ =>
    Restore.setPort x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  let v := arg.snd.snd.snd
  let i := (arg.fst.pair (arg.snd.fst.pair v)).seq Owner.P.owner
  (arg.fst.pair (arg.snd.snd.fst.pair (i.pair v))).seq Trie.P.store

abbrev Job := ℕ × Files × Atlas
abbrev Insert := Job × Indices × ℕ
def addEdge : Code ℝ (fun x : Insert =>
    Restore.addEdge x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let v := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd.snd)).seq Search.P.load
  let n := arg.fst.fst
  let t := arg.fst.snd.snd
  let h := (n.pair (t.pair (arg.snd.fst.pair v.fst))).seq setPort
  (n.pair (t.pair (h.pair v.snd.fst))).seq setPort

def touch : Code ℝ (fun x : Job × Indices × List ℕ =>
    Restore.touch x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  scan arg.snd.snd arg.snd.fst ((arg.fst.fst.pair arg.snd).seq addEdge)

theorem port_time (n : ℕ) (h : Indices) (i : ℕ) : port.time (n,h,i) ≤ 151*n+50 := by
  have := Trie.P.get_time (W:=ℝ) n i h
  unfold port; scalar_time; omega

theorem setPort_time (n : ℕ) (t : Atlas) (h : Indices) (v : ℕ) :
    setPort.time (n,t,h,v) ≤ 450*square n := by
  have := Owner.P.owner_time n t v
  have := Trie.P.store_time n h (owner n t v) v
  have := square_le n
  unfold setPort; scalar_time; unfold square at *; omega

theorem addEdge_time (n : ℕ) (b : Files) (t : Atlas) (h : Indices) (e : ℕ) :
    addEdge.time ((n,b,t),h,e) ≤ 1250*square n := by
  have := Search.P.load_time n b e
  have := setPort_time n t h (Search.load n b e).1
  have := setPort_time n t (Restore.setPort n t h (Search.load n b e).1) (Search.load n b e).2.1
  have := square_le n
  unfold addEdge; scalar_time; omega

theorem touch_time (n : ℕ) (b : Files) (t : Atlas) (h : Indices) (M : List ℕ) :
    touch.time ((n,b,t),h,M) ≤ 1300*square n*M.length+20 := by
  unfold touch
  apply le_trans (scan_le _ _ _ _ (1250*square n+15) ?_)
  · have := Nat.mul_le_mul_right M.length (square_le n)
    scalar_time; simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at *; omega
  · intro e _ ho; have := addEdge_time n b t ho e; scalar_time; omega

end
end GM.Restore.P

