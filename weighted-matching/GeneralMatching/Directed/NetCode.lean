import GeneralMatching.Directed.OffsetCode

/-! 残余グラフと全点一単位の供給列を有料で構成する。 -/
namespace GM.Directed
open WM WM.Machine WM.Machine.Code
open WM.Flow (Changes)
noncomputable section

def positive (L q : ℕ) (r : Result) (e : Arc) := !(decide (read L q r e ≤ 0))

theorem positive_spec {L q : ℕ} {r : Result} {l : Arcs} {x : Arc → ℕ}
    (h : ∀ e ∈ l, read L q r e = x e) : ExtraOf l x (positive L q r) := by
  intro e he
  simp [positive,h _ he]

abbrev Request := (ℕ × ℕ) × Result × Arcs

namespace P

def positive : Code ℝ (fun i : (ℕ × ℕ) × Result × Arc =>
    Directed.positive i.1.1 i.1.2 i.2.1 i.2.2) :=
  (read.binary (atom .zero) .le).unary .negB

def support : Code ℝ (fun i : Request =>
    i.2.2.filter (Directed.positive i.1.1 i.1.2 i.2.1)) :=
  arg.snd.snd.filter ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq positive)

def fwd : Code ℝ Directed.fwd := ((nat 2).binary arg.fst .mulI).pair arg.snd
def rev : Code ℝ Directed.rev :=
  (((nat 2).binary arg.fst .mulI).binary (atom .oneI) .plusI).pair (arg.snd.snd.fst.pair
    (arg.snd.fst.pair ((PairCode.zero.pair arg.snd.snd.snd).seq PairCode.sub)))
def extra : Code ℝ Directed.extra :=
  range.map ((((nat 2).binary arg.fst .mulI).binary arg.snd .plusI).pair
    (arg.snd.pair (arg.fst.pair PairCode.zero)))

def forward : Code ℝ (fun l : Arcs => l.map Directed.fwd) := arg.map (arg.snd.seq fwd)
def backward : Code ℝ (fun l : Arcs => l.map Directed.rev) := arg.map (arg.snd.seq rev)

def both : Code ℝ (fun i : Request =>
    i.2.2.map Directed.fwd ++ (i.2.2.filter (Directed.positive i.1.1 i.1.2 i.2.1)).map Directed.rev) :=
  (arg.snd.snd.seq forward).append (support.seq backward)

def net : Code ℝ (fun i : Request =>
    Directed.net i.1.2 i.2.2 (Directed.positive i.1.1 i.1.2 i.2.1)) :=
  both.append (arg.fst.snd.seq extra)

def supplies : Code ℝ Directed.supplies :=
  (range.map (arg.snd.pair (atom .one))).append
    ((arg.pair ((atom .zero).binary toWeight .minus)).binary (atom .nil) .cons)

def room : Code ℝ Directed.room :=
  ((nat 3).binary arg .mulI).binary (atom .oneI) .plusI

theorem support_time (L q : ℕ) (r : Result) (l : Arcs) :
    support.time ((L,q),r,l) ≤ (302*L+430)*l.length+20 := by
  unfold support
  apply le_trans (filter_le _ _ _ (302*L+370) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro e _
    have := read_time L q r e
    unfold positive
    scalar_time; omega

theorem extra_time (q : ℕ) : extra.time q ≤ 160*q+30 := by
  have := range_time (W:=ℝ) q
  unfold extra
  apply le_trans (map_le _ _ _ 80 ?_)
  · rw [List.length_range]; omega
  · intro v _
    unfold PairCode.zero
    scalar_time; rw [nat_time]; omega

theorem forward_time (l : Arcs) : forward.time l ≤ 130*l.length+10 := by
  unfold forward
  apply le_trans (map_le _ _ _ 70 ?_)
  · scalar_time; omega
  · intro e _
    unfold fwd
    scalar_time; rw [nat_time]; omega

theorem backward_time (l : Arcs) : backward.time l ≤ 180*l.length+10 := by
  unfold backward
  apply le_trans (map_le _ _ _ 130 ?_)
  · scalar_time; omega
  · intro e _
    have := PairCode.sub_time 0 (wt e)
    unfold rev PairCode.zero
    scalar_time
    rw [nat_time]
    unfold wt at *
    omega

theorem both_time (L q : ℕ) (r : Result) (l : Arcs) :
    both.time ((L,q),r,l) ≤ (302*L+800)*l.length+100 := by
  have := support_time L q r l
  have := forward_time l
  have := backward_time (l.filter (Directed.positive L q r))
  have := List.length_filter_le (Directed.positive L q r) l
  unfold both
  apply le_trans (append_le _ _ _)
  scalar_time
  rw [List.length_map]
  simp only [Nat.add_mul] at *
  omega

theorem net_time (L q : ℕ) (r : Result) (l : Arcs) :
    net.time ((L,q),r,l) ≤ (302*L+900)*l.length+160*q+200 := by
  have := both_time L q r l
  have := extra_time q
  have := List.length_filter_le (Directed.positive L q r) l
  unfold net
  apply le_trans (append_le _ _ _)
  scalar_time
  simp only [List.length_append,List.length_map,Nat.add_mul] at *
  omega

theorem supplies_time (q : ℕ) : supplies.time q ≤ 200*q+100 := by
  have := range_time (W:=ℝ) q
  have := toWeight_time (W:=ℝ) q
  have hm : (range.map (arg.snd.pair (atom .one))).time (W:=ℝ) q ≤ 110*q+40 := by
    apply le_trans (map_le _ _ _ 20 ?_)
    · rw [List.length_range]; omega
    · intro i _; scalar_time; omega
  unfold supplies
  apply le_trans (append_le _ _ _)
  scalar_time
  simp only [arg,snd,List.length_map,List.length_range] at *
  omega

theorem room_time (q : ℕ) : room.time q ≤ 25 := by
  unfold room
  scalar_time; rw [nat_time]; omega

end P
end
end GM.Directed
