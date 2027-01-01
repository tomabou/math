import GeneralMatching.Launch.State

/-! 所属表を一度作ってから、マッチングの初期ラベルと予約を順に計算する。 -/
namespace GM.Launch.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit Walk
noncomputable section

def index : Code ℝ (fun z : ℕ × Listing => Launch.index z.1 z.2) :=
  let t := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq Owner.P.install
  (arg.pair Owner.P.tags).seq ((t.pair arg.snd).pair (arg.fst.seq GM.P.parents))

def prepare : Code ℝ (fun z : (ℕ × Files × Finish.Situation) × IndexData =>
    Launch.prepare z.1.1 z.1.2.1 z.1.2.2 z.2) :=
  let n := arg.fst.fst
  let b := arg.fst.snd.fst
  let x := arg.fst.snd.snd
  let a := arg.snd
  let c := ((n.pair (b.pair a.fst.fst)).pair x.snd.snd).seq mates
  let h := ((n.pair (a.snd.pair (c.pair x.snd.fst))).pair x.fst).seq cards
  let A := (n.pair (a.snd.pair (x.fst.pair x.snd.fst))).seq amounts
  a.fst.pair (h.pair A)

def roots : Code ℝ (fun z : ℕ × Listing => Launch.roots z.1 z.2) :=
  (arg.fst.pair (GM.P.parents.pair arg.snd)).seq GM.P.rootIds

def numbers : Code ℝ (fun w : GM.Edges => w.map Prod.fst) := arg.map arg.snd.fst

def startAt : Code ℝ (fun z : Finish.Supply × Listing × Tables =>
    Launch.startAt z.1 z.2.1 z.2.2) :=
  let n := arg.fst.fst
  let m := arg.fst.snd.fst
  let w := arg.fst.snd.snd.fst
  let b := arg.fst.snd.snd.snd
  let l := arg.snd.fst
  let h := arg.snd.snd
  let empty := (atom .empty).pair ((atom .empty).pair (atom .empty))
  let r := (n.pair l).seq roots
  let pool := (((n.pair b).pair h).pair (empty.pair (r.pair (w.seq numbers)))).seq Alarm.P.refill
  let site := h.fst.pair (h.snd.fst.pair ((n.pair l).seq Trie.P.table))
  let env := (n.pair m).pair (b.pair ((n.pair w).seq Visit.P.divide))
  let log := (n.pair (m.pair l)).seq Walk.P.reserve
  env.pair (((atom .zero).pair site).pair ((h.snd.snd.pair pool).pair log))

def launch : Code ℝ Launch.launch :=
  let n := arg.fst.fst
  let b := arg.fst.snd.snd.snd
  let l := arg.snd.fst
  let a := (n.pair l).seq index
  let h := ((n.pair (b.pair arg.snd)).pair a).seq prepare
  (arg.fst.pair (l.pair h)).seq startAt

theorem index_time (n : ℕ) (l : Listing) :
    index.time (n,l) ≤ (1217*n+1100)*l.length+(613*n+690)*cells l+220 := by
  have := Owner.P.tags_time n l
  have := Owner.P.install_time n l (Owner.tags n l)
  have := GM.P.parents_time n l
  unfold index; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem prepare_time (n : ℕ) (b : Files) (x : Finish.Situation) (a : IndexData) :
    prepare.time ((n,b,x),a) ≤
      1450*square n*x.2.2.length+(1519*n+960)*x.1.length+360 := by
  have := mates_time n b a.1.1 x.2.2
  have := cards_time n a.2 (Launch.mates n b a.1.1 x.2.2) x.2.1 x.1
  have := amounts_time n a.2 x.1 x.2.1
  unfold prepare; scalar_time
  simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem roots_time (n : ℕ) (l : Listing) :
    roots.time (n,l) ≤ (231*n+220)*cells l+(151*n+290)*l.length+90 := by
  have := GM.P.parents_time n l
  have := GM.P.rootIds_time n (parents n l) l
  unfold roots; scalar_time; simp only [Nat.add_mul] at *; omega

theorem numbers_time (w : GM.Edges) : numbers.time w ≤ 50*w.length+10 := by
  unfold numbers
  apply le_trans (map_le _ _ _ 6 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

theorem startAt_time (n m : ℕ) (w : GM.Edges) (b : Files) (l : Listing) (h : Tables) :
    startAt.time ((n,m,w,b),l,h) ≤
      4850*square n*((Launch.roots n l).length+w.length) + (764*n+490)*w.length +
      (613*n+640)*l.length + (231*n+220)*cells l + (151*n+180)*(4*m) + 700 := by
  have := roots_time n l
  have := numbers_time w
  have := Alarm.P.refill_time ((n,b),h) Alarm.blank (Launch.roots n l) (w.map Prod.fst)
  have := Trie.P.table_time (W:=ℝ) n l
  have := Visit.P.divide_time n w
  have := Walk.P.reserve_time n m l
  unfold startAt; scalar_time
  simp only [Alarm.blank,List.length_map,Nat.add_mul,Nat.mul_assoc] at *; omega

end
end GM.Launch.P
