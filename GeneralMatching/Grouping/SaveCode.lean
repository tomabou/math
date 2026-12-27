import GeneralMatching.Grouping.Save

/-! 記録の保存、印の決定と期間の更新に用いる擬似コード。 -/
namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section
open Marks

def history : Code ℝ (fun x : Listing × Rows3 => GM.history x.1 x.2) :=
  (arg.snd.map arg.snd.fst).append ((arg.fst.seq (expand arg.snd)).map arg.snd.fst)

def resetMarks : Code ℝ (fun x : ℕ × ℕ × ℕ × Values =>
    GM.resetMarks x.1 x.2.1 x.2.2.1 x.2.2.2) :=
  branch (((nat 2).binary arg.snd.snd.fst .mulI).binary arg.snd.fst .leI)
    (atom .empty) ((arg.fst.pair arg.snd.snd.snd).seq Trie.P.table)

def deficit : Code ℝ (fun w : Raw => w.2.1.length - w.1.length) :=
  arg.snd.fst.len.binary arg.fst.len .minusI

def account (p : Near.Plan) : Code ℝ (fun x : ℕ × ℕ × ℕ × ℕ × Raw =>
    GM.account p x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let w := arg.snd.snd.snd.snd
  let d := w.seq deficit
  let a := (arg.fst.pair (arg.snd.fst.pair ((arg.snd.snd.snd.fst.seq toWeight).pair w))).seq
    (Marks.P.select p)
  d.pair ((arg.fst.pair (arg.snd.snd.fst.pair (d.pair a))).seq resetMarks)

def save : Code ℝ (fun x : ℕ × Crop × List ℕ × Listing × Counts =>
    GM.save x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  let a := arg.snd.fst
  let r := arg.snd.snd.snd.fst
  let x := arg.snd.snd.snd.snd
  let h := (a.fst.pair a.snd.snd.snd.fst).seq history
  x.fst.pair ((r.append a.fst).pair (((arg.fst.pair a.snd.fst).seq Trie.P.table).pair
    (((arg.fst.pair (r.seq numbered)).seq bag).pair (((arg.fst.pair h).seq bag).pair
      (x.snd.pair arg.snd.snd.fst)))))

abbrev Batch := ℕ × ℕ × ℕ × ℕ
def collect (p : Near.Plan) : Code ℝ (fun x : Batch × Crop × Peel.Record × Listing =>
    GM.collect p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let a := arg.snd.fst
  let z := arg.snd.snd.fst
  let r := arg.snd.snd.snd
  let b := arg.fst
  let w := (b.fst.pair (z.fst.fst.pair (r.pair (a.snd.snd.snd.snd.pair
    (a.snd.snd.fst.pair a.snd.snd.snd.fst))))).seq supply
  let x := (b.fst.pair (b.snd.fst.pair (b.snd.snd.fst.pair (b.snd.snd.snd.pair w)))).seq (account p)
  (b.fst.pair (a.pair (z.fst.snd.pair (r.pair x)))).seq save

def harvest (p : Near.Plan) : Code ℝ (fun x : Batch × ℕ × Crop × Peel.Record =>
    GM.harvest p x.1.1 x.1.2.1 x.1.2.2.1 x.1.2.2.2 x.2.1 x.2.2.1 x.2.2.2) :=
  let a := arg.snd.snd.fst
  let z := arg.snd.snd.snd
  let r := (arg.fst.fst.pair (((nat 2).binary arg.snd.fst .mulI).pair
    (a.fst.pair z.snd))).seq freeNames
  (arg.fst.pair (a.pair (z.pair r))).seq (collect p)

theorem history_time (l : Listing) (w : Rows3) :
    history.time (l,w) ≤ 170*(l.length+cells l+w.length)+80 := by
  have ex := expand_time (key:=Prod.snd) arg.snd (by intros; scalar_time; omega) l
  have left := map_le (Γ:=Listing × Rows3) (W:=ℝ) arg.snd arg.snd.fst
    (l,w) 10 (fun _ _ => by scalar_time; omega)
  have right := map_le (Γ:=Listing × Rows3) (W:=ℝ) (arg.fst.seq (expand arg.snd)) arg.snd.fst
    (l,w) 10 (fun _ _ => by scalar_time; omega)
  unfold history
  apply le_trans (append_le _ _ _)
  simp only [List.length_map,size_flat,Nat.mul_add,fst,snd,arg,time_seq,time_atom,Op.steps] at *
  omega

theorem resetMarks_time (n k d : ℕ) (a : Values) :
    resetMarks.time (n,k,d,a) ≤ (231*n+110)*a.length+80 := by
  have := Trie.P.table_time (W:=ℝ) n a
  unfold resetMarks; scalar_time; simp only [nat_time]; split <;> omega

theorem deficit_time (w : Raw) :
    deficit.time w ≤ 15*(w.2.1.length+w.1.length)+24 := by
  have := len_le (Γ:=Raw) (W:=ℝ) arg.snd.fst w
  have := len_le (Γ:=Raw) (W:=ℝ) arg.fst w
  unfold deficit
  scalar_time; simp only [Nat.mul_add,arg,fst,snd,time_seq,time_atom,Op.steps] at *
  omega

theorem account_time {n Q k D : ℕ} {w : Raw} {m : Market} {u : ℕ → ℕ} {p : Near.Plan}
    (input : Data m Q D u w) (good : Near.Good p n) (big : 4*Marks.size Q ≤ 2^n) :
    (account p).time (n,Q,k,D,w) ≤ cost p n + (231*n+200)*Q+250 := by
  obtain ⟨⟨t,_,cat⟩,elapsed⟩ := select_spec input good big
  have d := deficit_time w
  have := input.left.bound input.ha
  have := input.right.bound input.hd
  have := input.scale
  have := toWeight_time (W:=ℝ) D
  have := (resetMarks_time n k (w.2.1.length-w.1.length) (Marks.select p (n,Q,D,w))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (cat.bound input.hv)) _)
  unfold account; scalar_time
  simp only [Nat.add_mul,Nat.mul_add] at *
  omega


theorem save_time (n : ℕ) (a : Crop) (M : List ℕ) (r : Listing) (x : Counts) :
    save.time (n,a,M,r,x) ≤ (231*n+360)*(a.1.length+cells a.1+a.2.1.length+a.2.2.2.1.length+
      r.length)+280 := by
  have h := history_time a.1 a.2.2.2.1
  have := bag_time n (GM.history a.1 a.2.2.2.1)
  have := numbered_time r
  have := bag_time n (GM.numbered r)
  have := Trie.P.table_time (W:=ℝ) n a.2.1
  have := append_le (Γ:=ℕ × Crop × List ℕ × Listing × Counts) (W:=ℝ)
    arg.snd.snd.snd.fst arg.snd.fst.fst (n,a,M,r,x)
  unfold save; scalar_time
  simp only [arg,fst,snd,time_seq,time_atom,Op.steps,GM.history,GM.numbered,List.length_append,
    List.length_map,size_flat,Nat.mul_add,Nat.add_mul] at *
  omega

end
end GM.P

