import Rank2.OnlineLocal.InitialIndex

/-! Editing one key descends only through the occupied dyadic block.
An unused child simply projects the old bank.  The control work here
pays for comparing endpoints, halving and routing. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Block
open Online Keys.Tree
variable {m n h b w d a c : ℕ} {W : Wire}
variable {i : Line m} {l r : Keys.Tree (Line m)}

theorem skip_eq (e : Fast.Labels d n) (hi : i ∉ l.keys) :
    Keys.Tree.edit e i l = .snd := by
  cases l <;> simp [keys,Keys.Tree.edit] at hi ⊢
  all_goals simp [hi]

@[macro_inline] def skip (e : Tagger d n) (hi : i ∉ l.keys) :
    EC (Keys.Tree.edit e.labels.spec i l) 2048 1 :=
  EC.snd.relabel (skip_eq e.labels.spec hi).symm

@[macro_inline] def joinUp (e : Tagger d n) (s t : Keys.Tree (Line m)) :
    EC (carry s t e.labels.spec) 2048 224 := by
  exact (EC.pair
    (.seq (.pair .fst (.pair (.seq (.seq .snd .fst) .fst) (.seq (.seq .snd .snd) .fst)))
      (.seq e.gate .fst)) .snd).pad

@[macro_inline] def editJoin (e : Tagger d n) (hi : i ∈ l.keys ∪ r.keys)
    (L : EC (Keys.Tree.edit e.labels.spec i l) 2048 a)
    (R : EC (Keys.Tree.edit e.labels.spec i r) 2048 c) :
    EC (Keys.Tree.edit e.labels.spec i (.fork l r)) 2048 (a+c+256) := by
  rw [Keys.Tree.edit,ite_eq_left hi]
  exact ((EC.pair (.seq .fst .fst) (.pair
    (.seq (.pair .fst (.seq (.seq .snd .snd) .fst)) L)
    (.seq (.pair .fst (.seq (.seq .snd .snd) .snd)) R))).seq
    (joinUp e l r)).pad (by omega)

def editSlot (e : Tagger d n) (i j : Line m) :
    EC (Keys.Tree.edit e.labels.spec i (.leaf j)) 2048 32 := by emit_ec

def editWalk (e : Tagger d n) (i : Line m) : (h b w : ℕ) → w=2^h →
    EC (Keys.Tree.edit e.labels.spec i (part m h b)) 2048 (512*(h+1))
  | 0,b,_,_ => by
    by_cases hp : b < 2*m
    · rw [occupied hp]
      exact (editSlot e i _).control.pad
    · rw [padding hp,Keys.Tree.edit]
      exact EC.snd.control.pad
  | h+1,b,w,hs => by
    by_cases hp : b ≤ (number m i).val ∧ (number m i).val < b+w
    · have hi := (present hs i).mpr hp
      rw [full hs,keys] at hi
      rw [full hs]
      have hd : w = w/2+w/2 := by rw [half hs,hs,pow_succ,Nat.mul_two]
      by_cases hq : (number m i).val < b+w/2
      · have hz : i ∉ (part m h (b+w/2)).keys := by rw [present (half hs)];omega
        exact (editJoin e hi (editWalk e i h b (w/2) (half hs)) (skip e hz)).control.control.pad
          (by omega)
      · have hz : i ∉ (part m h b).keys := by rw [present (half hs)];omega
        exact (editJoin e hi (skip e hz) (editWalk e i h (b+w/2) (w/2) (half hs))).control.control.pad
          (by omega)
    · have hz : i ∉ (part m (h+1) b).keys := by rw [present hs];exact hp
      exact (skip e hz).control.pad (by omega)

end Rank2.OnlineLocal.Block
