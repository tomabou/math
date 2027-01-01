import GeneralMatching.Walk.Edit

/-! 予約番号の列と閉路表の管理。取り消しは閉路表の一か所だけを更新する。 -/
namespace GM.Walk.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit
noncomputable section

def alive : Code ℝ (fun x : ℕ × Rings × Named => Walk.alive x.1 x.2.1 x.2.2) :=
  ((arg.fst.pair (arg.snd.fst.pair arg.snd.snd.fst)).seq Trie.P.get).unary .present
def replay : Code ℝ (fun x : ℕ × Rings × Listing => Walk.replay x.1 x.2.1 x.2.2) :=
  arg.snd.snd.filter ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq alive)
def reserve : Code ℝ (fun x : ℕ × ℕ × Listing => Walk.reserve x.1 x.2.1 x.2.2) :=
  let l := arg.snd.snd
  let b := (arg.fst.pair (l.seq GM.P.numbered)).seq GM.P.bag
  l.pair ((arg.fst.pair (((nat 4).binary arg.snd.fst .mulI).pair b)).seq GM.P.slots)
def eraseRing : Code ℝ (fun x : ℕ × Rings × ℕ => Walk.eraseRing x.1 x.2.1 x.2.2) :=
  (arg.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair (atom .none)))).seq Trie.P.write
def addRing : Code ℝ (fun x : ℕ × Rings × ℕ × Ports =>
    Walk.addRing x.1 x.2.1 x.2.2.1 x.2.2.2) := Trie.P.store
def prepend : Code ℝ (fun x : Log × ℕ × Ports => Walk.prepend x.1 x.2.1 x.2.2) :=
  (arg.snd.binary arg.fst.fst .cons).pair (arg.fst.snd.unary .tail)

theorem alive_time (n : ℕ) (c : Rings) (u : Named) : alive.time (n,c,u) ≤ 151*n+72 := by
  have := Trie.P.get_time (W:=ℝ) n u.1 c
  unfold alive; scalar_time; omega

theorem replay_time (n : ℕ) (c : Rings) (l : Listing) :
    replay.time (n,c,l) ≤ (151*n+180)*l.length+24 := by
  unfold replay
  apply le_trans (filter_le _ _ _ (151*n+110) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i _; have := alive_time n c i; scalar_time; omega

theorem reserve_time (n m : ℕ) (l : Listing) :
    reserve.time (n,m,l) ≤ (231*n+240)*l.length+(151*n+180)*(4*m)+150 := by
  have := GM.P.numbered_time l
  have := GM.P.bag_time n (numbered l)
  have := GM.P.slots_time n (4*m) (bag n (numbered l))
  have len : (numbered l).length = l.length := by simp [numbered]
  unfold reserve; scalar_time
  simp only [nat_time,len,Nat.add_mul,Nat.mul_assoc] at *; omega

theorem eraseRing_time (n : ℕ) (c : Rings) (i : ℕ) :
    eraseRing.time (n,c,i) ≤ 231*n+92 := by
  have := Trie.P.write_time (W:=ℝ) n i c none
  unfold eraseRing; scalar_time; omega

theorem addRing_time (n : ℕ) (c : Rings) (i : ℕ) (p : Ports) :
    addRing.time (n,c,i,p) ≤ 231*n+105 := Trie.P.store_time .. 

theorem prepend_time (b : Log) (i : ℕ) (p : Ports) :
    prepend.time (b,i,p) ≤ 25 := by unfold prepend; scalar_time; omega

end
end GM.Walk.P

