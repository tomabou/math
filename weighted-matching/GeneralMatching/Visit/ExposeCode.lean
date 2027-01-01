import GeneralMatching.Visit.Expose

/-! 旧所属を照会し、現在価格を保存する。旧表を参照するので列の順序に依存しない。 -/
namespace GM.Visit.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm
noncomputable section

def adjust : Code ℝ (fun x : From × ℕ => Visit.adjust x.1 x.2) :=
  let n := arg.fst.fst.fst
  let τ := arg.fst.fst.snd
  let i := (n.pair (arg.fst.snd.fst.pair arg.snd)).seq Owner.P.owner
  let h := (n.pair (arg.fst.snd.snd.fst.pair i)).seq Alarm.P.read
  let a := (n.pair (arg.fst.snd.snd.snd.pair arg.snd)).seq Trie.P.price
  (a.binary ((τ.pair h).seq Alarm.P.offset) .plus).binary τ .minus

def update : Code ℝ (fun x : From × Reals × ℕ => Visit.update x.1 x.2.1 x.2.2) :=
  let a := (arg.fst.pair arg.snd.snd).seq adjust
  (arg.fst.fst.fst.pair (arg.snd.fst.pair (arg.snd.snd.pair a))).seq Trie.P.store

def expose : Code ℝ (fun x : From × List ℕ => Visit.expose x.1 x.2) :=
  scan arg.snd arg.fst.snd.snd.snd ((arg.fst.fst.pair arg.snd).seq update)

theorem adjust_time (u : From) (v : ℕ) :
    adjust.time (u,v) ≤ 510*square u.1.1 := by
  have := Owner.P.owner_time u.1.1 u.2.1 v
  have := Alarm.P.read_time u.1.1 u.2.2.1 (owner u.1.1 u.2.1 v)
  have := Trie.P.price_time (W:=ℝ) u.1.1 u.2.2.2 v
  have := Alarm.P.offset_time u.1.2 (Alarm.read u.1.1 u.2.2.1 (owner u.1.1 u.2.1 v))
  have := square_le u.1.1
  unfold adjust; scalar_time; unfold square at *; omega

theorem update_time (u : From) (A : Reals) (v : ℕ) :
    update.time (u,A,v) ≤ 745*square u.1.1 := by
  have := adjust_time u v
  have := Trie.P.store_time u.1.1 A v (Visit.adjust u v)
  have := square_le u.1.1
  unfold update; scalar_time; omega

theorem expose_time (u : From) (l : List ℕ) :
    expose.time (u,l) ≤ 780*square u.1.1*l.length + 25 := by
  unfold expose
  apply le_trans (scan_le _ _ _ _ (745*square u.1.1+18) ?_)
  · have := Nat.mul_le_mul_right l.length (square_pos u.1.1)
    scalar_time; simp only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] at *; omega
  · intro i _ a; have := update_time u a i; scalar_time; omega

end
end GM.Visit.P

