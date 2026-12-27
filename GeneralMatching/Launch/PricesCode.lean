import GeneralMatching.Launch.MatesCode

/-! 実数値の価格表を扱う前順走査と、時刻ゼロの節点表の構築費用。 -/
namespace GM.Launch.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit Walk
noncomputable section

def level : Code ℝ (fun x : (ℕ × Indices × Reals) × Reals × Named =>
    Launch.level x.1.1 x.1.2.1 x.1.2.2 x.2.1 x.2.2) :=
  let i := arg.snd.snd.fst
  let key := arg.fst.fst.pair (arg.fst.snd.fst.pair i)
  let base := branch (key.seq GM.P.existsAt)
    ((arg.fst.fst.pair (arg.snd.fst.pair (key.seq GM.P.locate))).seq Trie.P.price) (atom .zero)
  base.binary ((arg.fst.fst.pair (arg.fst.snd.snd.pair i)).seq Trie.P.price) .plus

def amounts : Code ℝ (fun x : ℕ × Indices × Listing × Reals =>
    Launch.amounts x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  (arg.fst.pair (arg.snd.snd.fst.pair
    (arg.fst.pair (arg.snd.fst.pair arg.snd.snd.snd)))).seq (GM.P.forward level)

abbrev Request := ℕ × Indices × Indices × Reals

def row : Code ℝ (fun x : Request × ℕ =>
    Launch.row x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2) :=
  let n := arg.fst.fst
  let parent := (n.pair (arg.fst.snd.fst.pair arg.snd)).seq GM.P.existsAt
  let mate := (n.pair (arg.fst.snd.snd.fst.pair arg.snd)).seq Trie.P.get
  let label := branch parent (atom .none) ((mate.pair (atom .none)).unary .some)
  let price := (n.pair (arg.fst.snd.snd.snd.pair arg.snd)).seq Trie.P.price
  arg.snd.pair (label.pair (price.pair (atom .zero)))

def cards : Code ℝ (fun x : Request × Listing =>
    Launch.cards x.1.1 x.1.2.1 x.1.2.2.1 x.2 x.1.2.2.2) :=
  (arg.fst.fst.pair (arg.fst.pair (arg.snd.seq GM.P.numbered))).seq (GM.P.build row)

theorem level_time (n : ℕ) (p : Indices) (Y A : Reals) (u : Named) :
    level.time ((n,p,Y),A,u) ≤ 604*n+340 := by
  have := GM.P.existsAt_time n p u.1
  have := GM.P.locate_time n p u.1
  have := Trie.P.price_time n A (locate n p u.1)
  have := Trie.P.price_time n Y u.1
  unfold level; scalar_time
  split <;> omega

theorem amounts_time (n : ℕ) (p : Indices) (l : Listing) (Y : Reals) :
    amounts.time (n,p,l,Y) ≤ (835*n+510)*l.length+50 := by
  have := GM.P.forward_time level n l (n,p,Y) (604*n+340)
    (fun a _ t => level_time n p Y t a)
  unfold amounts; scalar_time; simp only [Nat.add_mul,Nat.mul_assoc] at *; omega

theorem row_time (n : ℕ) (p q : Indices) (Y : Reals) (i : ℕ) :
    row.time ((n,p,q,Y),i) ≤ 453*n+225 := by
  have := GM.P.existsAt_time n p i
  have := Trie.P.get_time (W:=ℝ) n i q
  have := Trie.P.price_time n Y i
  unfold row; scalar_time
  split <;> omega

theorem cards_time (n : ℕ) (p q : Indices) (Y : Reals) (l : Listing) :
    cards.time ((n,p,q,Y),l) ≤ (684*n+450)*l.length+60 := by
  have := GM.P.numbered_time l
  have := GM.P.build_time row n (n,p,q,Y) (numbered l) (453*n+225)
    (fun i _ => row_time n p q Y i)
  unfold cards; scalar_time
  simp only [numbered,List.length_map,Nat.add_mul,Nat.mul_assoc] at *
  omega

end
end GM.Launch.P
