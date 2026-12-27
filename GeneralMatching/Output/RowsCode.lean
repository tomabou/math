import GeneralMatching.Output.Rows

/-! 根のフィルタ、道の連結、実時刻の価格の読み出し。 -/
namespace GM.Output.P
open WM WM.Machine WM.Machine.Code Search Owner Alarm Visit Walk
noncomputable section

abbrev Sources := (ℕ × Files) × Atlas × Cards

def endpoint : Code ℝ (fun x : (ℕ × Files) × Atlas × ℕ =>
    owner x.1.1 x.2.1 (Search.load x.1.1 x.1.2 x.2.2).1) :=
  let edge := (arg.fst.fst.pair (arg.fst.snd.pair arg.snd.snd)).seq Search.P.load
  (arg.fst.fst.pair (arg.snd.fst.pair edge.fst)).seq Owner.P.owner

def testPair : Code ℝ (fun x : (Sources × ℕ) × Search.Label =>
    if x.2.1.isSome && !x.2.2.isSome then
      decide (owner x.1.1.1.1 x.1.1.2.1
        (Search.load x.1.1.1.1 x.1.1.1.2 (x.2.1.getD 0)).1 = x.1.2)
    else false) :=
  let e := arg.snd.fst.binary (atom .zeroI) .getD
  let a := (arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair e)).seq endpoint
  branch ((arg.snd.fst.unary .present).binary ((arg.snd.snd.unary .present).unary .negB) .andB)
    (a.binary arg.fst.snd .eqI) (atom (.flag false))

def keepPair : Code ℝ (fun x : Sources × ℕ =>
    Output.keepPair x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) :=
  let c := (arg.fst.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)).seq Alarm.P.label
  c.extend testPair

def untouched : Code ℝ (fun x : Sources × List ℕ =>
    Output.untouched x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) :=
  let c := (arg.fst.fst.fst.fst.pair (arg.fst.fst.snd.snd.pair arg.snd)).seq Alarm.P.label
  (arg.snd.filter ((arg.fst.fst.pair arg.snd).seq keepPair)).map
    (c.fst.binary (atom .zeroI) .getD)

def interior : Code ℝ (fun x : ℕ × Cards × ℕ => Output.interior x.1 x.2.1 x.2.2) :=
  (Alarm.P.label.fst.unary .present).binary (Alarm.P.label.snd.unary .present) .andB

def turnAt : Code ℝ (fun x : (ℕ × Cards × Bits) × ℕ =>
    Output.turnAt x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let c := (arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq Alarm.P.label
  branch ((arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)).seq GM.P.markedAt)
    (c.fst.binary (atom .zeroI) .getD) (c.snd.binary (atom .zeroI) .getD)

def rotated : Code ℝ (fun x : (ℕ × Cards × Bits) × List ℕ =>
    Output.rotated x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let test := (arg.fst.fst.fst.pair (arg.fst.fst.snd.fst.pair arg.snd)).seq interior
  (arg.snd.filter test).map ((arg.fst.fst.pair arg.snd).seq turnAt)

def mids : Code ℝ Search.mids := arg.map arg.snd.snd.fst

def both : Code ℝ Output.both :=
  (arg.fst.snd.seq mids).append (arg.snd.snd.seq mids)

def amounts : Code ℝ (fun x : (ℕ × ℝ × Cards) × Listing =>
    Output.amounts x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let c := (arg.fst.fst.fst.pair (arg.fst.fst.snd.snd.pair arg.snd.fst)).seq Alarm.P.read
  arg.snd.map (arg.snd.fst.pair ((arg.fst.fst.snd.fst.pair c).seq Alarm.P.value))

theorem endpoint_time (n : ℕ) (file : Files) (t : Atlas) (e : ℕ) :
    endpoint.time ((n,file),t,e) ≤ 360*square n := by
  have := Search.P.load_time n file e
  have := Owner.P.owner_time n t (Search.load n file e).1
  have := square_le n
  unfold endpoint; scalar_time; unfold square at *; omega

theorem testPair_time (n : ℕ) (file : Files) (t : Atlas) (h : Cards) (i : ℕ) (c : Search.Label) :
    testPair.time ((((n,file),t,h),i),c) ≤ 360*square n+90 := by
  have := endpoint_time n file t (c.1.getD 0)
  unfold testPair; rw [time_branch]; split <;> scalar_time <;> omega

theorem keepPair_time (n : ℕ) (file : Files) (t : Atlas) (h : Cards) (i : ℕ) :
    keepPair.time (((n,file),t,h),i) ≤ 1000*square n := by
  have := Alarm.P.label_time n h i
  have := testPair_time n file t h i (label n h i)
  have := square_le n
  unfold keepPair; scalar_time; omega

theorem interior_time (n : ℕ) (h : Cards) (i : ℕ) :
    interior.time (n,h,i) ≤ 302*n+160 := by
  have := Alarm.P.label_time n h i
  unfold interior; scalar_time; omega

theorem turnAt_time (n : ℕ) (h : Cards) (b : Bits) (i : ℕ) :
    turnAt.time ((n,h,b),i) ≤ 302*n+200 := by
  have := Alarm.P.label_time n h i
  have := GM.P.markedAt_time n b i
  unfold turnAt; scalar_time; split <;> omega

private theorem select_time {Γ : Type} {rows : Γ → List ℕ} {test : Γ × ℕ → Bool}
    {read : Γ × ℕ → ℕ} (l : Code ℝ rows) (f : Code ℝ test) (m : Code ℝ read)
    (x : Γ) (A B : ℕ) (a : ∀ i, f.time (x,i) ≤ A) (b : ∀ i, m.time (x,i) ≤ B) :
    ((l.filter f).map m).time x ≤ l.time x + (92+A+B)*(rows x).length+12 := by
  apply le_trans (map_le _ _ _ B (fun i _ => b i))
  have := filter_le l f x A (fun i _ => a i)
  have := Nat.mul_le_mul_left (43+B) (List.length_filter_le (fun i => test (x,i)) (rows x))
  simp only [Nat.add_mul] at *
  omega

theorem untouched_time (n : ℕ) (file : Files) (t : Atlas) (h : Cards) (l : List ℕ) :
    untouched.time (((n,file),t,h),l) ≤ 1400*square n*l.length+20 := by
  unfold untouched
  apply le_trans (select_time _ _ _ _ (1000*square n+20) (151*n+115) ?_ ?_)
  · have := Nat.mul_le_mul_right l.length (square_le n)
    scalar_time; simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at *; omega
  · intro i; have := keepPair_time n file t h i; scalar_time; omega
  · intro i; have := Alarm.P.label_time n h i; scalar_time; omega

theorem rotated_time (n : ℕ) (h : Cards) (b : Bits) (l : List ℕ) :
    rotated.time ((n,h,b),l) ≤ 700*square n*l.length+20 := by
  unfold rotated
  apply le_trans (select_time _ _ _ _ (302*n+200) (302*n+230) ?_ ?_)
  · have := Nat.mul_le_mul_right l.length (square_le n)
    scalar_time; simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at *; omega
  · intro i; have := interior_time n h i; scalar_time; omega
  · intro i; have := turnAt_time n h b i; scalar_time; omega

theorem mids_time (p : Road) : mids.time p ≤ 55*p.length+10 := by
  unfold mids
  apply le_trans (map_le _ _ _ 10 ?_)
  · scalar_time; omega
  · intros; scalar_time; omega

theorem both_time (z : Search.Result) : both.time z ≤ 100*(Output.both z).length+50 := by
  have := mids_time z.1.2
  have := mids_time z.2.2
  unfold both
  apply le_trans (append_le _ _ _)
  scalar_time; simp only [Output.both,List.length_append,Search.mids,List.length_map]; omega

theorem amounts_time (n : ℕ) (τ : ℝ) (h : Cards) (w : Listing) :
    amounts.time ((n,τ,h),w) ≤ (151*n+250)*w.length+12 := by
  unfold amounts
  apply le_trans (map_le _ _ _ (151*n+205) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro a _
    have := Alarm.P.read_time n h a.1
    have := Alarm.P.value_time τ (Alarm.read n h a.1)
    scalar_time; omega

end
end GM.Output.P
