import GeneralMatching.Core.Number

/-! 番号の付け替え、出力の復元と寸法の計算。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def blank {A : Type} : Code ℝ (fun _ : A => GM.blank) :=
  (atom .zeroI).pair ((atom .zeroI).pair ((atom .zeroI).pair (.atom .zero)))

def renumber : Code ℝ GM.renumber := sequence.map (arg.snd.fst.pair arg.snd.snd.snd)

def fetchOne : Code ℝ (fun x : (ℕ × Trie.T GM.Edge) × ℕ =>
    Trie.lookup x.1.1 x.1.2 x.2 GM.blank) :=
  ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq Trie.P.get).binary blank .getD

def fetch : Code ℝ (fun x : ℕ × GM.Edges × List ℕ => GM.fetch x.1 x.2.1 x.2.2) :=
  let t := (arg.fst.pair (arg.snd.fst.seq sequence)).seq Trie.P.table
  ((arg.fst.pair t).pair arg.snd.snd).seq (each fetchOne)

def dimension : Code ℝ (fun x : ℕ × ℕ => GM.dimension x.1 x.2) :=
  (nat 128).binary ((arg.snd.binary arg.fst .plusI).binary (nat 2) .plusI) .mulI

def depthFor (H : ℕ) : Code ℝ (fun x : ℕ × ℕ => GM.depthFor H x.1 x.2) :=
  ((nat 6).binary dimension .mulI).seq (Directed.P.level H)

def width : Code ℝ (fun x : ℕ × ℕ => Phase.width x.1 x.2) :=
  ((((nat 64).binary arg.fst .mulI).binary arg.snd .plusI).binary
    (atom .oneI) .minusI).binary arg.snd .divI

theorem renumber_time (w : GM.Edges) : renumber.time w ≤ 205*w.length+55 := by
  have := sequence_time w
  unfold renumber; apply le_trans (map_le _ _ _ 20 ?_)
  · rw [sequence_length]; omega
  · intros; scalar_time; omega

theorem fetchOne_time (n : ℕ) (t : Trie.T GM.Edge) (i : ℕ) :
    fetchOne.time ((n,t),i) ≤ 151*n+80 := by
  have := Trie.P.get_time (W:=ℝ) n i t
  unfold fetchOne blank; scalar_time; omega

theorem fetch_time (n : ℕ) (w : GM.Edges) (M : List ℕ) :
    fetch.time (n,w,M) ≤ (231*n+250)*w.length+(151*n+135)*M.length+100 := by
  have := sequence_time w
  have := Trie.P.table_time (W:=ℝ) n (GM.sequence w)
  have := each_time fetchOne (n,Trie.table n (GM.sequence w)) M (151*n+80)
    (fun _ _ => fetchOne_time ..)
  unfold fetch; scalar_time
  simp only [sequence_length,Nat.add_mul] at *
  omega

theorem dimension_time (v m : ℕ) : dimension.time (v,m) ≤ 550 := by
  unfold dimension; scalar_time; simp only [nat_time]; omega

theorem depthFor_time (H v m : ℕ) :
    (depthFor H).time (v,m) ≤ 4*H+24000*GM.dimension v m+2400 := by
  have := Directed.P.level_time H (6*GM.dimension v m)
  have := dimension_time v m
  unfold depthFor; scalar_time; simp only [nat_time]; omega

theorem width_time (v k : ℕ) : width.time (v,k) ≤ 285 := by
  unfold width; scalar_time; simp only [nat_time]; omega

end
end GM.P

