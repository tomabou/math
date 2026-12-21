import WLMI.Delay.SparseBuild

/-! # The two failure transitions edit at most one target each -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

omit [DecidableEq K] in
theorem col_set (hd : d < L) (c : Height n) (A : Mat K r n) (e : Fin n) :
    colData L A (update c e d) = update (colData L A c) e 0 := by
  funext f
  by_cases he : f = e <;> simp [colData,okA,he,hd.not_ge]; rfl

omit [DecidableEq K] in
theorem row_set (hd : d < L ∨ T ≤ d) (b : Height r) (A : Mat K r n) (j : Fin r) :
    rowData L T A (update b j d) = update (rowData L T A b) j 0 := by
  funext v
  by_cases he : v = j
  · have ht : ¬ (L ≤ d ∧ d < T) := by omega
    simp [rowData,okB,he,ht]
  · simp [rowData,okB,he]; rfl

def mate (a : Names r n) (i : Fin r) := (a.1 i).bind (locate a.2)

def lower (a : Names r n) (b : Height r) (i : Fin r) (d : ℕ) :=
  match mate a i with
  | none => b
  | Option.some j => update b j d

omit [DecidableEq K] in
theorem lower_eq (hz : Valid D F z.pair) (i : Fin r) (d : ℕ) :
    lower z.names z.V i d = dropB z.pair z.V i d := by
  funext j
  unfold lower mate dropB
  change (match (z.pair.1.2 i).bind (locate z.pair.2.2) with
    | none => z.V
    | Option.some k => update z.V k d) j = _
  cases hi : z.pair.1.2 i with
  | none => simp
  | some e =>
    obtain ⟨k,hk⟩ := hz.mate hi
    by_cases he : j = k
    · simp [he,hk,locate_ok hz.bb hk]
    · have hn : z.pair.2.2 j ≠ some e := fun h => he (hz.bb.unique h hk)
      simp [hn,he,locate_ok hz.bb hk]

def killed (z : Thin K r n) (e : Fin n) (d : ℕ) : Thin K r n :=
  (z.1,z.2.1,update z.C e d)

def lowered (z : Thin K r n) (i : Fin r) (d : ℕ) : Thin K r n :=
  (z.1,(z.names,(z.X,z.Y),update z.U i d,lower z.names z.V i d),z.C)

omit [DecidableEq K] in
theorem Kept.kill (hz : Kept L T p o z) (hd : d < L) (e : Fin n) :
    Kept L T p o (killed z e d) := by
  refine ⟨hz.honest,hz.cols.restrict ?_,hz.rows⟩
  intro f hf
  change L ≤ update z.C e d f at hf
  have hne : f ≠ e := by rintro rfl; simp at hf; omega
  rw [update_of_ne hne] at hf
  exact ⟨hf,rfl,update_of_ne hne ..⟩

omit [DecidableEq K] in
theorem Kept.lowered_ok (hz : Kept L T p o z) (hd : d < L) (i : Fin r) :
    Kept L T p o (lowered z i d) := by
  refine ⟨hz.honest,hz.cols,hz.rows.restrict ?_⟩
  intro j hj
  change okB L T (lower z.names z.V i d) j at hj
  suffices he : lower z.names z.V i d j = z.V j from
    ⟨by simpa [okB,he] using hj,rfl,he⟩
  unfold lower at *
  cases he : mate z.names i with
  | none => rfl
  | some k =>
    rw [he] at hj
    have hne : j ≠ k := by rintro rfl; simp [okB] at hj; omega
    exact update_of_ne hne ..

def omitRow (s : Pool J.R) : Option (Fin r) → Pool J.R
  | none => s
  | Option.some i => erase J.R s i

def removeE (s : State J) (e : Fin n) (d : ℕ) : State J :=
  ((s.1.1,s.1.2.1,J.H.set s.1.2.2 e d),erase J.C s.2.1 e,s.2.2)

def dropInfo (a : Info r n) (i : Fin r) (d : ℕ) : Info r n :=
  (a.1,a.2.1,update a.2.2.1 i d,lower a.1 a.2.2.2 i d)

def removeI (s : State J) (i : Fin r) (d : ℕ) : State J :=
  ((s.1.1,dropInfo s.1.2.1 i d,s.1.2.2),s.2.1,omitRow J s.2.2 (mate s.1.2.1.1 i))

theorem removeE_eq (hz : Kept L T p o z) (hd : d < L) (e : Fin n) (w : Bits n l) :
    removeE J (encode J L T o z w) e d = encode J L T o (killed z e d) w := by
  simp only [removeE,encode,pack,records,J.H.write,erase_eq J.C le_rfl w hz.cols.ok]
  change (_,load J.C _ _ _ _,_) =
    (_,load J.C le_rfl w o.1 (colData L z.A.1.A (update z.C e d)),_)
  rw [col_set hd]
  rfl

theorem removeI_eq (hz : Kept L T p o z) (hd : d < L) (i : Fin r) (w : Bits n l) :
    removeI J (encode J L T o z w) i d = encode J L T o (lowered z i d) w := by
  simp only [removeI,encode,pack,records]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  change omitRow J (load J.R J.size w o.2 (rowData L T z.B.1.A z.V)) (mate z.names i) =
    load J.R J.size w o.2 (rowData L T z.B.1.A (lower z.names z.V i d))
  unfold lower
  cases mate z.names i with
  | none => rfl
  | some j => rw [omitRow,row_set (.inl hd),erase_eq J.R J.size w hz.rows.ok]

end WLMI.Sparse
end

/-! # Recording a failed probe -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

def mateCode : Build K (fun z : Names r n × Fin r => mate z.1 z.2) (100+300*r) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Names r n × Fin r => z.1.1 z.2)
      (f := fun _ => none) (g := fun z e => locate z.1.2 e) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · apply locateCode <;> scalar
    · intro z; unfold mate; cases z.1.1 z.2 <;> rfl
  · omega

abbrev DropIn (r n : ℕ) := Info r n × Fin r × ℕ

def dropCode : Build K (fun z : DropIn r n => dropInfo z.1 z.2.1 z.2.2)
    (400+500*r) := by
  apply Build.limit
  · unfold dropInfo
    apply pair
    · scalar
    · apply pair
      · scalar
      · apply pair
        · apply Build.replace <;> scalar
        · refine' (casesO (K := K) (p := fun z : DropIn r n => mate z.1.1 z.2.1)
            (f := fun z => z.1.2.2.2)
            (g := fun z j => update z.1.2.2.2 j z.2.2) _ _ _).equal _
          rotate_left 3
          · exact (pair (atom .fst).proj₁ (atom .snd).proj₁).seq mateCode
          · scalar
          · apply Build.replace <;> scalar
          · intro z; unfold lower; cases mate z.1.1 z.2.1 <;> rfl
  · omega

def rowErase : Build K (fun z : Pool J.R × Option (Fin r) => omitRow J z.1 z.2)
    (100+entryFee h l*n+l*(35+40*(n+r))) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Pool J.R × Option (Fin r) => z.2)
      (f := fun z => z.1) (g := fun z i => erase J.R z.1 i) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · exact (pair (atom .fst).proj₁ (atom .snd)).seq (eraseCode J.R)
    · intro z; cases z.2 <;> rfl
  · rw [max_eq_right (by omega)]; ring_nf; omega

def editFee (h l : ℕ) := 4000000 * scaleFactor h l

theorem edit_le (hr : 0 < r) (hn : r ≤ n) (h l : ℕ) :
    10000+1000*r+100*(h+1)+entryFee h l*n+l*(35+40*(n+r)) ≤ editFee h l*n := by
  have := Nat.le_mul_of_pos_right h (hr.trans_le hn)
  have := Nat.le_mul_of_pos_right l (hr.trans_le hn)
  have := Nat.mul_le_mul_left l hn
  unfold editFee entryFee scaleFactor
  ring_nf at *
  omega

abbrev Delete := State J × Fin n × ℕ
abbrev Remove := State J × Fin r × ℕ

def removeECode : Build K (fun z : Delete J => removeE J z.1 z.2.1 z.2.2) (editFee h l*r) := by
  apply Build.limit
  · unfold removeE
    apply pair
    · apply pair
      · scalar
      · apply pair
        · scalar
        · apply Build.seq (q := J.H.change)
            (f := fun z : Delete J => (z.1.1.2.2,z.2.1,z.2.2)); scalar
    · apply pair
      · exact (pair (atom .fst).proj₂.proj₁ (atom .snd).proj₁).seq (eraseCode J.C)
      · scalar
  · apply le_trans _ (edit_le J.pos le_rfl h l)
    ring_nf; omega

def removeICode : Build K (fun z : Remove J => removeI J z.1 z.2.1 z.2.2) (editFee h l*n) := by
  apply Build.limit
  · unfold removeI
    apply pair
    · apply pair
      · scalar
      · apply pair
        · exact (pair (atom .fst).proj₁.proj₂.proj₁ (atom .snd)).seq dropCode
        · scalar
    · apply pair
      · scalar
      · exact (pair (atom .fst).proj₂.proj₂
          ((pair (atom .fst).proj₁.proj₂.proj₁.proj₁ (atom .snd).proj₁).seq mateCode)).seq
            (rowErase J)
  · apply le_trans _ (edit_le J.pos J.size h l)
    ring_nf; omega

end WLMI.Sparse
end

/-! # Commit a paired update, refreshing the pools at the outer checkpoint -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

def refresh (g : Packs K r n) :=
  if last g.1.2.1 then true else last g.2.2.1

def bumpCore (T : ℕ) (s : Core J) (i j : Fin r) (e : Fin n) (v : Option (Fin r)) : Core J :=
  ((next s.1.1 i e,next s.1.2 j e),changeInfo T s.2.1 i j e v,J.H.set s.2.2 e 0)

def forget (a : Records J) (j : Fin r) (e : Fin n) : Records J :=
  (erase J.C a.1 e,erase J.R a.2 j)

def repair (L T : ℕ) (w : Bits n l) (s : State J) (g : Core J) (j : Fin r) (e : Fin n) :
    Records J :=
  if refresh s.1.1 then allData J L T g (s.2.1.1,s.2.2.1) w else forget J s.2 j e

def commit (L T : ℕ) (w : Bits n l) (s : State J)
    (i j : Fin r) (e : Fin n) (v : Option (Fin r)) : State J :=
  let g := bumpCore J T s.1 i j e v
  (g,repair J L T w s g j e)

theorem bumpCore_eq (z : Thin K r n) (i j : Fin r) (e : Fin n) (v : Option (Fin r)) :
    bumpCore J T (pack J z) i j e v = pack J (pushArc T z i j e v) := by
  simp only [bumpCore,pack,J.H.write]; rfl

theorem commit_eq (hz : Kept L T p o z) (hl : 0 < L) (w : Bits n l)
    (i j : Fin r) (e : Fin n) (v : Option (Fin r)) :
    commit J L T w (encode J L T o z w) i j e v = encode J L T o (pushArc T z i j e v) w := by
  simp only [commit,encode,bumpCore_eq,repair]
  split
  · rw [allData_pack]; rfl
  · rename_i h
    have ha : ¬ last z.1.1.2.1 = true := fun ht => h (by simp [refresh,pack,ht])
    have hb : ¬ last z.1.2.2.1 = true := fun ht => h (by simp [refresh,pack,ht])
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change erase J.C (load J.C le_rfl w o.1 (colData L z.A.1.A z.C)) e =
        load J.C le_rfl w o.1 (colData L (next z.A i e).1.A (update z.C e 0))
      rw [Delay.unchanged _ _ _ ha,col_set hl,erase_eq J.C le_rfl w hz.cols.ok]
    · change erase J.R (load J.R J.size w o.2 (rowData L T z.B.1.A z.V)) j =
        load J.R J.size w o.2 (rowData L T (next z.B j e).1.A (update z.V j T))
      rw [Delay.unchanged _ _ _ hb,row_set (.inr le_rfl),erase_eq J.R J.size w hz.rows.ok]

abbrev Move (r n : ℕ) := Triple r n × Option (Fin r)
abbrev EditIn (r n : ℕ) := Info r n × Move r n

def namesCode : Build K (fun z : EditIn r n =>
    replaceNames z.1.1 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2) (300+200*r) := by
  apply Build.limit
  · unfold replaceNames
    apply pair
    · apply Build.replace <;> scalar
    · apply Build.replace
      · refine' (casesO (K := K) (p := fun z : EditIn r n => z.2.2)
          (f := fun z => z.1.1.2) (g := fun z j => update z.1.1.2 j none) _ _ _).equal _
        rotate_left 3
        · scalar
        · scalar
        · apply Build.replace <;> scalar
        · intro z; cases z.2.2 <;> rfl
      · scalar
      · scalar
  · omega

def infoCode (T : ℕ) : Build K (fun z : EditIn r n =>
    changeInfo T z.1 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2) (600+500*r) := by
  apply Build.limit
  · unfold changeInfo boost
    apply pair
    · exact namesCode
    · apply pair
      · apply pair
        · scalar
        · apply Build.replace
          · scalar
          · scalar
          · apply radd
            · scalar
            · exact atom .one
      · apply pair <;> apply Build.replace _ _ (natural T) <;> scalar
  · omega

def refreshCode : Build K (@refresh K r n) 70 := by
  apply Build.limit
  · unfold refresh
    exact branch ((atom .fst).seq firstTest) (atom .yes) ((atom .snd).seq firstTest)
  · decide

end WLMI.Sparse
end

/-! # Payment for a paired pivot follows the actual counters -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}
variable (J : Kit K r n h l)

def dues (M : Shapes) (z : Dict K r n) :=
  baseFee (outer r) (inner r)+fee z (small M r n) (big M r n)

def pivotCost (M : Shapes) (h l : ℕ) (g : Packs K r n) :=
  dues M g.1+dues M g.2+6*editFee h l*n+(if refresh g then rebuildCost h l n r else 0)

abbrev CoreIn := Core J × Move r n

def baseCode (T : ℕ) (M : Shapes) :
    Meter K (fun z : CoreIn J => bumpCore J T z.1 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2)
      (fun z => dues M z.1.1.1+dues M z.1.1.2+editFee h l*n) := by
  let p : Build K (fun z : CoreIn J => (z.1.1.1,z.2.1.1,z.2.1.2.2)) 40 := by
    apply Build.limit; scalar; decide
  let q : Build K (fun z : CoreIn J => (z.1.1.2,z.2.1.2.1,z.2.1.2.2)) 40 := by
    apply Build.limit; scalar; decide
  let a : Build K (fun z : CoreIn J => (z.1.2.1,z.2)) 12 := by
    apply Build.limit; scalar; decide
  let b : Build K (fun z : CoreIn J => (z.1.2.2,z.2.1.2.2,0)) 30 := by
    apply Build.limit; scalar; decide
  let pc := updateCode (K := K) M J.pos J.size
  apply (((p.meter.seq pc).pair (q.meter.seq pc)).pair
    (((a.seq (infoCode T)).pair (b.seq J.H.change)).meter)).weaken
  intro z
  dsimp only [dues]
  have := edit_le J.pos J.size h l
  omega

abbrev RepairIn := (((Bits n l × State J) × Move r n) × Core J)

def rebuildCode (L T : ℕ) :
    Build K (fun z : RepairIn J =>
      allData J L T z.2 (z.1.1.2.2.1.1,z.1.1.2.2.2.1) z.1.1.1) (100+rebuildCost h l n r) := by
  apply Build.limit
  · apply Build.seq (q := allCode J L T) (f := fun z : RepairIn J =>
      (z.2,(z.1.1.2.2.1.1,z.1.1.2.2.2.1),z.1.1.1)); scalar
  · omega

def forgetCode : Build K (fun z : RepairIn J => forget J z.1.1.2.2 z.1.2.1.2.1 z.1.2.1.2.2)
    (2*editFee h l*n) := by
  apply Build.limit
  · unfold forget
    apply pair
    · apply Build.seq (q := eraseCode J.C)
        (f := fun z : RepairIn J => (z.1.1.2.2.1,z.1.2.1.2.2)); scalar
    · apply Build.seq (q := eraseCode J.R)
        (f := fun z : RepairIn J => (z.1.1.2.2.2,z.1.2.1.2.1)); scalar
  · have ht := edit_le J.pos J.size h l
    have hu := Nat.mul_le_mul_left (entryFee h l) J.size
    ring_nf at ht hu ⊢
    omega

def repairCode (L T : ℕ) :
    Meter K (fun z : RepairIn J => repair J L T z.1.1.1 z.1.1.2 z.2 z.1.2.1.2.1 z.1.2.1.2.2)
      (fun z => 3*editFee h l*n+(if refresh z.1.1.2.1.1 then rebuildCost h l n r else 0)) := by
  let p : Build K (fun z : RepairIn J => refresh z.1.1.2.1.1) 100 :=
    ((atom .fst).proj₁.proj₂.proj₁.proj₁.seq refreshCode).limit (by decide)
  apply (Meter.branch p (rebuildCode J L T).meter (forgetCode J).meter).weaken
  intro z
  have ht := edit_le J.pos J.size h l
  split <;> ring_nf at * <;> omega

abbrev CommitIn := (Bits n l × State J) × Move r n

def commitCode (L T : ℕ) (M : Shapes) :
    Meter K (fun z : CommitIn J =>
      commit J L T z.1.1 z.1.2 z.2.1.1 z.2.1.2.1 z.2.1.2.2 z.2.2)
      (fun z => pivotCost M h l z.1.2.1.1) := by
  let p : Build K (fun z : CommitIn J => (z.1.2.1,z.2)) 12 := by
    apply Build.limit; scalar; decide
  apply (((atom .copy).meter.pair (p.meter.seq (baseCode J T M))).seq
    ((atom .snd).meter.pair (repairCode J L T))).weaken
  intro z
  dsimp only [pivotCost]
  have ht := edit_le J.pos J.size h l
  ring_nf at ht ⊢
  omega

end WLMI.Sparse
end

/-! # Amortization with a separate reserve for rebuilding the search trees -/
noncomputable section
namespace WLMI.Sparse
open Function Layer Sketch WLMI.Ordering LV Delay MM
variable {K : Type} [Field K] [DecidableEq K] {r n L T l h d : ℕ}
  {p q : Wt n} {i j : Fin r} {e f : Fin n} {st : Stack r n}
open Model Model.Build Gauss
variable {X : Type} {a b t m k : ℕ} {z : Thin K r n} {o : Maps r n} {D F : Tab K r n}

def allowance (M : Shapes) (h l n r : ℕ) :=
  (rate M + 10000000*scaleFactor h l)*n*MM.root r

def fund (M : Shapes) (h l : ℕ) (g : Dict K r n) :=
  credit g (levy M r n) (allowance M h l n r)

def reserve (M : Shapes) (h l : ℕ) (g : Packs K r n) := fund M h l g.1 + fund M h l g.2

theorem rebuild_bound (M : Shapes) (hr : 0 < r) (hn : r ≤ n) (h l : ℕ) :
    big M r n + rebuildCost h l n r ≤ outer r * allowance M h l n r := by
  have hr' : r ≤ outer r * MM.root r := by
    by_cases he : MM.root r ≤ outer r
    · exact (root_sq r).trans (by rw [sq];gcongr)
    have hx : r ≤ outer r ^ 2 := by
      unfold outer; rw [← pow_mul]; exact (scale_lo r).trans (scale_le r (by decide))
    exact hx.trans (by rw [sq];gcongr; omega)
  apply (Nat.add_le_add (big_le M hr hn)
    (Nat.mul_le_mul_left (10000000*scaleFactor h l*n) hr')).trans_eq
  unfold allowance levy; ring

theorem fund_step (M : Shapes) (hr : 0 < r) (hn : r ≤ n) (h l : ℕ)
    (g : Dict K r n) (i : Fin r) (e : Fin n) :
    dues M g + (if last g.2.1 then rebuildCost h l n r else 0) + fund M h l (next g i e) ≤
      baseFee (outer r) (inner r)+levy M r n+allowance M h l n r + fund M h l g := by
  unfold dues fund
  rw [Nat.add_assoc _ (fee ..),extra]
  have ht := amortize g i e (small_le M hr hn) (rebuild_bound M hr hn h l)
  omega

def single (M : Shapes) (h l : ℕ) := (60000000+5*rate M)*scaleFactor h l
def perPivot (M : Shapes) (h l n r : ℕ) := single M h l*n*MM.root r

theorem pair_step (M : Shapes) (hr : 0 < r) (hn : r ≤ n) (h l : ℕ)
    (g : Packs K r n) (i j : Fin r) (e : Fin n) :
    pivotCost M h l g + 100 + reserve M h l (next g.1 i e,next g.2 j e) ≤
      perPivot M h l n r + reserve M h l g := by
  have ha := fund_step M hr hn h l g.1 i e
  have hb := fund_step M hr hn h l g.2 j e
  have hc : (if refresh g then rebuildCost h l n r else 0) ≤
      (if last g.1.2.1 then rebuildCost h l n r else 0)+
      (if last g.2.2.1 then rebuildCost h l n r else 0) := by
    unfold refresh
    cases last g.1.2.1 <;> cases last g.2.2.1 <;> simp
  have hd := base_le hr
  have hm : 0 < MM.root r := Nat.succ_pos _
  have he : 1 ≤ scaleFactor h l := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have hf : n ≤ scaleFactor h l*n*MM.root r :=
    (Nat.le_mul_of_pos_left n he).trans (Nat.le_mul_of_pos_right _ hm)
  have hg := Nat.le_mul_of_pos_right (scaleFactor h l*n) hm
  have hh := Nat.mul_le_mul_left (rate M*n*MM.root r) he
  have hu : 2*(baseFee (outer r) (inner r)+levy M r n+allowance M h l n r)+
      6*editFee h l*n+100 ≤ perPivot M h l n r := by
    unfold levy allowance editFee perPivot single
    ring_nf at hd hf hg hh ⊢; omega
  dsimp only [pivotCost,reserve]
  omega

end WLMI.Sparse
end
