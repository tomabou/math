import WLMI.Scaling.LayerOrder
import WLMI.Scaling.LayerDigitCost
import WLMI.Arrays.Buffer

/-!
# A blocking phase on delayed dictionaries

The ideal trace uses the same two dictionaries as the implementation.
Reading the denoted matrices here is only a specification. The commands
access them through the projections of the corresponding search trees.
-/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}

abbrev Packs (K : Type) (r n : ℕ) := Dict K r n × Dict K r n
abbrev Names (r n : ℕ) := Lab r n × Lab r n
abbrev Info (r n : ℕ) := Names r n × Prices r × Height r × Height r
abbrev Thin (K : Type) (r n : ℕ) := Packs K r n × Info r n × Height n
abbrev Maps (r n : ℕ) := Perm n × Perm r

abbrev Thin.A (z : Thin K r n) := z.1.1
abbrev Thin.B (z : Thin K r n) := z.1.2
abbrev Thin.names (z : Thin K r n) := z.2.1.1
abbrev Thin.X (z : Thin K r n) := z.2.1.2.1.1
abbrev Thin.Y (z : Thin K r n) := z.2.1.2.1.2
abbrev Thin.U (z : Thin K r n) := z.2.1.2.2.1
abbrev Thin.V (z : Thin K r n) := z.2.1.2.2.2
abbrev Thin.C (z : Thin K r n) := z.2.2
def Thin.pair (z : Thin K r n) : Pair K r n :=
  ((z.A.1.out,z.names.1),(z.B.1.out,z.names.2))
def Thin.frame (z : Thin K r n) : Frame K r n :=
  (z.pair,(z.X,z.Y),z.U,z.V,z.C)

def okA (L : ℕ) (c : Height n) (e : Fin n) := L ≤ c e
def okB (L T : ℕ) (b : Height r) (j : Fin r) := L ≤ b j ∧ b j < T
instance (L : ℕ) (c : Height n) (e : Fin n) : Decidable (okA L c e) :=
  inferInstanceAs (Decidable (L ≤ c e))
instance (L T : ℕ) (b : Height r) (j : Fin r) : Decidable (okB L T b j) :=
  inferInstanceAs (Decidable (L ≤ b j ∧ b j < T))

def neg (y : Wt r) : Wt r := fun j => 0-y j

structure Honest (w : Packs K r n) : Prop where
  left : Active w.1 w.1.1.out
  right : Active w.2 w.2.1.out

structure Kept (L T : ℕ) (p : Wt n) (o : Maps r n) (z : Thin K r n) : Prop where
  honest : Honest z.1
  cols : Ranked o.1 p z.C (okA L z.C)
  rows : Ranked o.2 (neg z.Y) z.V (okB L T z.V)

variable {o : Maps r n} {z : Thin K r n}

def replaceNames (a : Names r n) (i j : Fin r) (e : Fin n) (v : Option (Fin r)) : Names r n :=
  (update a.1 i (some e),update (match v with
    | none => a.2
    | some k => update a.2 k none) j (some e))

def changeInfo (T : ℕ) (a : Info r n) (i j : Fin r) (e : Fin n) (v : Option (Fin r)) :
    Info r n :=
  (replaceNames a.1 i j e v,(a.2.1.1,boost a.2.1.2 j),
    update a.2.2.1 i T,update a.2.2.2 j T)

def pushArc (T : ℕ) (z : Thin K r n) (i j : Fin r) (e : Fin n) (v : Option (Fin r)) :
    Thin K r n :=
  ((next z.A i e,next z.B j e),changeInfo T z.2.1 i j e v,update z.C e 0)

theorem show_next {w : Dict K r n} (hw : Active w w.1.out) (i : Fin r) (e : Fin n) :
    (next w i e).1.out = Matrix.of (pivot w.1.out i e) :=
  (Active.next hw i e).left

theorem push_eq (hz : Honest z.1) (i j : Fin r) (e : Fin n) (v : Option (Fin r)) :
    (pushArc T z i j e v).frame = applyArc T z.frame i j e v := by
  have ha := show_next hz.left i e
  have hb := show_next hz.right j e
  cases v <;> simp only [Thin.frame,Thin.pair,pushArc,Thin.A,Thin.B,ha,hb] <;> rfl

theorem Honest.after (hz : Honest z.1) (i j : Fin r) (e : Fin n) (v : Option (Fin r)) :
    Honest (pushArc T z i j e v).1 := by
  constructor
  · change Active (next z.1.1 i e) (next z.1.1 i e).1.out
    rw [show_next hz.left]
    exact Active.next hz.left i e
  · change Active (next z.1.2 j e) (next z.1.2 j e).1.out
    rw [show_next hz.right]
    exact Active.next hz.right j e

theorem Kept.after (hz : Kept L T p o z) (hl : 0 < L)
    (i j : Fin r) (e : Fin n) (v : Option (Fin r)) :
    Kept L T p o (pushArc T z i j e v) := by
  refine ⟨hz.honest.after i j e v,hz.cols.restrict ?_,hz.rows.restrict ?_⟩
  · intro f hf
    change L ≤ update z.C e 0 f at hf
    have hne : f ≠ e := by rintro rfl; simp at hf; omega
    rw [update_of_ne hne] at hf
    exact ⟨hf,rfl,update_of_ne hne ..⟩
  · intro k hk
    change L ≤ update z.V j T k ∧ update z.V j T k < T at hk
    have hne : k ≠ j := by rintro rfl; simp at hk
    rw [update_of_ne hne] at hk
    refine ⟨hk,?_,update_of_ne hne ..⟩
    change 0 - boost z.Y j k = 0 - z.Y k
    simp [boost,hne]

def undo (T : ℕ) : Stack r n → Thin K r n → Thin K r n
  | [], z => z
  | (i,j,e)::st, z => undo T st (pushArc T z i j e (st.head?.map fun t => t.2.1))

theorem Kept.undo_ok (hz : Kept L T p o z) (hl : 0 < L) (s : Stack r n) :
    Kept L T p o (undo T s z) ∧ (undo T s z).frame = rewind T s z.frame := by
  induction s generalizing z with
  | nil => exact ⟨hz,rfl⟩
  | cons g st ih =>
    rcases g with ⟨i,j,e⟩
    obtain ⟨hs,he⟩ := ih (hz.after hl i j e (st.head?.map fun t => t.2.1))
    rw [push_eq hz.honest] at he
    exact ⟨hs,he⟩

end WLMI.Sparse
end

/-! # Search pools for the two sides, with explicit dimension bounds -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}

def scaleFactor (h l : ℕ) := (h+1)*(l+1)
def entryFee (h l : ℕ) := 3000000*scaleFactor h l

abbrev CT (K : Type) [Field K] [DecidableEq K] (r n h l : ℕ) :=
  Forest (K := K) (columns (r := r) (n := n) (k := outer r) (l := inner r)) n l
    (entryFee h l*n*r) (entryFee h l*r) (entryFee h l*r)

abbrev RT (K : Type) [Field K] [DecidableEq K] (r n h l : ℕ) :=
  Forest (K := K) (rows (r := r) (n := n) (k := outer r) (l := inner r)) r l
    (entryFee h l*n*r) (entryFee h l*n) (entryFee h l*r)

structure Kit (K : Type) [Field K] [DecidableEq K] (r n h l : ℕ) where
  pos : 0 < r
  size : r ≤ n
  height : n ≤ 2^h
  C : CT K r n h l
  R : RT K r n h l
  H : Buffer.Store K ℕ n (100*(h+1)*n) (100*(h+1))

theorem cost_le {a : ℕ} (h l : ℕ) (hr : 0 < r) (ha : a ≤ 1000000*r) :
    cost a l h ≤ entryFee h l*r := by
  unfold cost
  calc
    _ ≤ (200*r+l*(1000000*r+40*r))*(h+1) := by gcongr <;> omega
    _ ≤ entryFee h l * r := by unfold entryFee scaleFactor; ring_nf; omega

def kit (hr : 0 < r) (hn : r ≤ n) (hh : n ≤ 2^h) (l : ℕ) : Kit K r n h l := by
  have hp := hr.trans_le hn
  have hc := cost_le h l hr (show 1 + r*40 ≤ 1000000*r by omega)
  have hb := cost_le h l hp (show 30+40*(n+r) ≤ 1000000*n by omega)
  have ht := cost_le h l hr (probe_le hr)
  refine ⟨hr,hn,hh,?_,?_,Buffer.balanced h hp hh⟩
  · apply (balanced columns l h hp hh).limit _ hc ht
    exact (Nat.mul_le_mul_right n hc).trans_eq (by ring)
  · apply (balanced rows l h hr (hn.trans hh)).limit _ hb ht
    exact Nat.mul_le_mul_right r hb

def colData (L : ℕ) (A : Mat K r n) (c : Height n) (e : Fin n) : Vec K r :=
  if okA L c e then A.col e else 0

def rowData (L T : ℕ) (A : Mat K r n) (b : Height r) (j : Fin r) : Delay.Source K r n :=
  if okB L T b j then Delay.row A j else 0

variable (J : Kit K r n h l)
abbrev Records := Pool J.C × Pool J.R

abbrev Core := Packs K r n × Info r n × J.H.Data
abbrev State := Core J × Records J

def pack (z : Thin K r n) : Core J := (z.1,z.2.1,J.H.load z.C)

def records (L T : ℕ) (o : Maps r n) (z : Thin K r n) (w : Bits n l) : Records J :=
  (load J.C le_rfl w o.1 (colData L z.A.1.A z.C),
   load J.R J.size w o.2 (rowData L T z.B.1.A z.V))

def encode (L T : ℕ) (o : Maps r n) (z : Thin K r n) (w : Bits n l) : State J :=
  (pack J z,records J L T o z w)

def selectL (p : Wt n) (s : State J) (i : Fin r) :=
  filterPick p (s.1.2.1.2.1.1 i) (pick J.C s.2.1 (s.1.1.1.1,i))

def selectR (q : Wt n) (s : State J) (e : Fin n) :=
  filterPick (neg s.1.2.1.2.1.2) (0-q e) (pick J.R s.2.2 (s.1.1.2.1,e))

theorem pick_best {B Q : Type} [AddCommMonoid B] {I : Interface K B Q d t}
    (A : Forest I m l a b k) (hm : m ≤ n) {g : Perm m} (hg : Ordering.Correct g)
    (v : Fin m → B) (q : Q) :
    Likely (fun w : Bits n l => Sketch.Best g.2 (fun i => I.L q (v i) ≠ 0)
      (pick A (load A hm w g v) q)) (2*m-1) :=
  pick_ok A hm hg (by intro i j h; simpa only [hg.pos] using h) v q

theorem col_eval (hz : Honest z.1) (i : Fin r) (e : Fin n) :
    (columns (K := K)).L (z.A.1,i) (colData L z.A.1.A z.C e) ≠ 0 ↔
      z.pair.1.1 i e ≠ 0 ∧ okA L z.C e := by
  change onCol (z.A.1,i) (colData L z.A.1.A z.C e) ≠ 0 ↔ _
  unfold colData
  split
  · rename_i h
    rw [Delay.Ready.column hz.left]
    exact (and_iff_left h).symm
  · rename_i h; simp [h]

theorem row_eval (hz : Honest z.1) (e : Fin n) (j : Fin r) :
    (rows (K := K)).L (z.B.1,e) (rowData L T z.B.1.A z.V j) ≠ 0 ↔
      z.pair.2.1 j e ≠ 0 ∧ okB L T z.V j := by
  change onRow (z.B.1,e) (rowData L T z.B.1.A z.V j) ≠ 0 ↔ _
  unfold rowData
  split
  · rename_i h
    rw [Delay.Ready.row_eval hz.right]
    exact (and_iff_left h).symm
  · rename_i h; simp [h]

end WLMI.Sparse
end

/-! # Exact reproduction of the two choices on a fixed ideal trace -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

theorem left_ok (hz : Kept L T p o z) (hg : Layer.Good z.pair z.X z.Y z.U z.V z.C p q T) (i : Fin r) :
    Likely (fun w : Bits n l =>
      selectL J p (encode J L T o z w) i = chooseL L z.pair z.X p z.C i) (2*n-1) := by
  apply (pick_best J.C le_rfl hz.cols.ok (colData L z.A.1.A z.C) (z.A.1,i)).map
  intro w hw
  have he := hz.cols.result (q := z.X i) (fun e he =>
    let hn := (col_eval hz.honest i e).mp he
    ⟨hn.2,hg.l hn.1⟩) hw
  refine he.trans ?_
  unfold chooseL
  congr 1
  funext e; apply propext
  rw [col_eval hz.honest]
  unfold Left okA
  tauto

theorem right_ok (hz : Kept L T p o z) (hg : Layer.Good z.pair z.X z.Y z.U z.V z.C p q T) (e : Fin n) :
    Likely (fun w : Bits n l =>
      selectR J q (encode J L T o z w) e = chooseR L z.pair z.Y q z.V e) (2*r-1) := by
  apply (pick_best J.R J.size hz.rows.ok (rowData L T z.B.1.A z.V) (z.B.1,e)).map
  intro w hw
  have he := hz.rows.result (q := 0-q e) (fun j he =>
    let hn := (row_eval hz.honest e j).mp he
    ⟨hn.2,sub_le_sub_left (hg.r hn.1) 0⟩) hw
  refine he.trans ?_
  unfold chooseR
  congr 1
  funext j; apply propext
  rw [row_eval hz.honest]
  simp only [neg,sub_right_inj,Right,okB]
  exact ⟨fun ⟨⟨hn,hj,_⟩,hy⟩ => ⟨⟨hn,hy⟩,hj⟩,
    fun h => ⟨⟨h.1.1,h.2,(hg.rt h.1).trans (hg.cap e)⟩,h.1.2⟩⟩

abbrev Choose (J : Kit K r n h l) (m : ℕ) := Wt n × State J × Fin m

def via {P : X → Option (Fin m)} (q : X → Fin m → Prop)
    [∀ x, DecidablePred (q x)] (pc : Build K P a)
    (qc : Build K (fun z : X × Fin m => decide (q z.1 z.2)) b) :
    Build K (fun x => match P x with
      | none => none
      | Option.some i => if q x i then Option.some i else none) (a+2+max 2 (b+1+max 4 2)) :=
  (casesO (g := fun x i => if q x i then Option.some i else none)
    pc (atom .nil) (Build.cond qc (Build.some (atom .snd)) (atom .nil))).equal
    (fun x => by cases P x <;> rfl)

def leftCode : Build K (fun u : Choose J r => selectL J u.1 u.2.1 u.2.2)
    (250+entryFee h l*r) := by
  apply Build.limit
  · let pc : Build K (fun z : Choose J r =>
        pick J.C z.2.1.2.1 (z.2.1.1.1.1.1,z.2.2)) (100+entryFee h l*r) := by
      apply Build.limit
      · apply Build.seq (q := pickCode J.C)
          (f := fun z : Choose J r => (z.2.1.2.1,z.2.1.1.1.1.1,z.2.2)); scalar
      · omega
    apply (via (fun z i => z.2.1.1.2.1.2.1.1 z.2.2 ≤ z.1 i) pc (by scalar)).equal
    intro u; unfold selectL; cases pick J.C u.2.1.2.1 (u.2.1.1.1.1.1,u.2.2) <;> rfl
  · omega

def rightCode : Build K (fun u : Choose J n => selectR J u.1 u.2.1 u.2.2)
    (250+entryFee h l*r) := by
  apply Build.limit
  · let pc : Build K (fun z : Choose J n =>
        pick J.R z.2.1.2.2 (z.2.1.1.1.2.1,z.2.2)) (100+entryFee h l*r) := by
      apply Build.limit
      · apply Build.seq (q := pickCode J.R)
          (f := fun z : Choose J n => (z.2.1.2.2,z.2.1.1.1.2.1,z.2.2)); scalar
      · omega
    apply (via (fun z i => 0-z.1 z.2.2 ≤ 0-z.2.1.1.2.1.2.1.2 i) pc
      (by apply rle <;> apply rsub <;> first | exact atom .zero | scalar)).equal
    intro u; unfold selectR; cases pick J.R u.2.1.2.2 (u.2.1.1.1.2.1,u.2.2) <;> rfl
  · omega

end WLMI.Sparse
end

/-! # Initializing or rebuilding both priority trees -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

def colCode (L : ℕ) :
    Build K (fun z : Mat K r n × Height n => colData L z.1 z.2)
      (1+n*(80+22*r)) := by
  apply Build.limit
  · apply table; unfold colData okA
    apply Build.cond
    · apply natLE (natural L); scalar
    · exact (pair (atom .fst).proj₁ (atom .snd)).seq getCol
    · apply table; exact atom .kzero
  · rw [max_eq_left (by omega)]
    ring_nf; omega

def rowCode (L T : ℕ) :
    Build K (fun z : Mat K r n × Height r => rowData L T z.1 z.2)
      (1+r*(130+40*(n+r))) := by
  apply Build.limit
  · apply table; unfold rowData okB
    apply Build.cond
    · apply both
      · apply natLE (natural L); scalar
      · apply equal (f := fun z : (Mat K r n × Height r) × Fin r =>
          decide (z.1.2 z.2 + 1 ≤ T))
        · exact natLE (nadd (by scalar) (atom .oneNat)) (natural T)
        · intro; simp
    · exact (pair (atom .fst).proj₁ (atom .snd)).seq Delay.rowCode
    · exact pair vzero vzero
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    omega

def allData (L T : ℕ) (a : Core J) (o : Maps r n) (w : Bits n l) : Records J :=
  (load J.C le_rfl w o.1 (colData L a.1.1.1.A (J.H.get a.2.2)),
   load J.R J.size w o.2 (rowData L T a.1.2.1.A a.2.1.2.2.2))

theorem allData_pack (L T : ℕ) (o : Maps r n) (z : Thin K r n) (w : Bits n l) :
    allData J L T (pack J z) o w = records J L T o z w := by
  simp only [allData,pack,J.H.read_all]; rfl

abbrev BuildIn := Core J × Maps r n × Bits n l

def rebuildCost (h l n r : ℕ) := 10000000*scaleFactor h l*n*r

theorem rebuild_le (hr : 0 < r) (hn : r ≤ n) (h l : ℕ) :
    1000+2*(entryFee h l*n*r)+n*(500+22*r+100*h+l*(101+r*40))+
      r*(500+40*(n+r)+l*(130+40*(n+r))) ≤ rebuildCost h l n r := by
  have h₁ : 1 ≤ n*r := Nat.mul_pos (hr.trans_le hn) hr
  have h₂ : n ≤ n*r := Nat.le_mul_of_pos_right _ hr
  have h₃ : r ≤ n*r := Nat.le_mul_of_pos_left _ (hr.trans_le hn)
  have h₄ : r*r ≤ n*r := Nat.mul_le_mul_right _ hn
  have := Nat.mul_le_mul_left l h₂
  have := Nat.mul_le_mul_left h h₂
  have := Nat.mul_le_mul_left l h₃
  have := Nat.mul_le_mul_left l h₄
  unfold entryFee rebuildCost scaleFactor
  ring_nf at *
  omega

def allCode (L T : ℕ) : Build K (fun z : BuildIn J => allData J L T z.1 z.2.1 z.2.2)
    (rebuildCost h l n r) := by
  apply Build.limit
  · unfold allData
    apply pair
    · apply Build.seq (q := loadCode J.C le_rfl (J.pos.trans_le J.size))
        (f := fun z : BuildIn J =>
           (z.2.2,z.2.1.1,colData L z.1.1.1.1.A (J.H.get z.1.2.2)))
      apply pair
      · scalar
      · apply pair
        · scalar
        · apply Build.seq (q := colCode L)
            (f := fun z : BuildIn J => (z.1.1.1.1.A,J.H.get z.1.2.2))
          exact pair (atom .fst).proj₁.proj₁.proj₁.proj₁ ((atom .fst).proj₂.proj₂.seq J.H.unload)
    · apply Build.seq (q := loadCode J.R J.size (J.pos.trans_le J.size))
        (f := fun z : BuildIn J =>
           (z.2.2,z.2.1.2,rowData L T z.1.1.2.1.A z.1.2.1.2.2.2))
      apply pair
      · scalar
      · apply pair
        · scalar
        · apply Build.seq (q := rowCode L T)
            (f := fun z : BuildIn J => (z.1.1.2.1.A,z.1.2.1.2.2.2))
          unfold Box.A; scalar
  · apply le_trans _ (rebuild_le J.pos J.size h l)
    ring_nf; omega

end WLMI.Sparse
end
