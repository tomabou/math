import WLMI.Delay.SpineUndo

/-! # Dispatching only the selected search action -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss Skin
open WLMI.Flag (partition untag tag front)
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}
variable (J : Kit K n h)

abbrev Job (r l : ℕ) := Cache J r l × ℕ × Mode n (n+n)
abbrev Return (r l : ℕ) := Job J r l ⊕ Cache J r l
abbrev Arguments (r l : ℕ) := (Bits (n+n) l × Cache J r l × ℕ) × Ticket n (n+n)
abbrev After1 (r l : ℕ) := Arguments J r l × (Ask n (n+n) ⊕ ((Fin (n+n) × Ask n (n+n)) ⊕ Stack n (n+n)))
abbrev After2 (r l : ℕ) := After1 J r l × ((Fin (n+n) × Ask n (n+n)) ⊕ Stack n (n+n))

def output (L : ℕ) (F : Pairing K n r) (o : Maps n (n+n)) (R : Perm n) (w : Bits (n+n) l) : Sparse.Exit K n (n+n) → Return J r l
  | .inl (z,d,u) => .inl (encode J L F o.1 R z w,d,u)
  | .inr z => .inr (encode J L F o.1 R z w)

def gotoCode : Build K (fun z : Arguments J r l × Option (Mode n (n+n)) =>
    match z.2 with
    | none => (Sum.inr z.1.1.2.1 : Return J r l)
    | Option.some u => Sum.inl (z.1.1.2.1,z.1.1.2.2,u)) 100 := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Arguments J r l × Option (Mode n (n+n)) => z.2)
      (f := fun z => (Sum.inr z.1.1.2.1 : Return J r l))
      (g := fun z u => (Sum.inl (z.1.1.2.1,z.1.1.2.2,u) : Return J r l)) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · scalar
    · intro z; cases z.2 <;> rfl
  · decide

def missCode : Build K (fun z : After1 J r l × Ask n (n+n) =>
    (Sum.inl (removeI J z.1.1.1.2.1 z.2.1 z.1.1.1.2.2,
      z.1.1.1.2.2+1,resumeAt z.2.2) : Return J r l)) (200+queryTime n r h l) := by
  apply Build.limit
  · apply left
    apply Build.pair
    · apply Build.seq (q := removeICode J)
        (f := fun z : After1 J r l × Ask n (n+n) => (z.1.1.1.2.1,z.2.1,z.1.1.1.2.2)); scalar
    · apply Build.pair
      · apply nadd _ (atom .oneNat) <;> scalar
      · exact (atom .snd).proj₂.seq resumeCode
  · omega

def skipCode : Build K (fun z : After2 J r l × Fin (n+n) × Ask n (n+n) =>
    (Sum.inl (removeE J z.1.1.1.1.2.1 z.2.1 z.1.1.1.1.2.2,
      z.1.1.1.1.2.2+1,Option.some z.2.2) : Return J r l)) (200+queryTime n r h l) := by
  apply Build.limit
  · apply left
    apply Build.pair
    · apply Build.seq (q := removeECode J)
        (f := fun z : After2 J r l × Fin (n+n) × Ask n (n+n) => (z.1.1.1.1.2.1,z.2.1,z.1.1.1.1.2.2))
      scalar
    · apply Build.pair
      · apply nadd _ (atom .oneNat) <;> scalar
      · scalar
  · omega

def extract : Build K (fun z : After2 J r l × Stack n (n+n) =>
    (z.1.1.1.1.1,z.2,z.1.1.1.1.2.1)) 50 := by apply Build.limit; scalar; decide

def saved : Build K (fun z : After2 J r l × Stack n (n+n) => (z.1.1.1.1.2.2,(none : Mode n (n+n))))
    50 := by apply Build.limit; scalar; decide

def dispatch (L T : ℕ) (M : Motor K n r h l) : Cmd K (Arguments J r l) (Return J r l) :=
  .sum (.atom .snd) (gotoCode J).program
    (.sum (.atom .snd) (missCode J).program
      (.sum (.atom .snd) (skipCode J).program
        (.seq (.pair (.seq (extract J).program (undoCode J L T M)) (saved J).program)
          (.atom .left))))

variable {g : Ticket n (n+n)}

theorem dispatch_ok (M : Motor K n r h l) (hz : Kept L T p o F z) (hl : 0 < L)
    (R : Perm n) (hv : Valid D (partition K n) z.pair) (hg : Sparse.Fits L z.U d g) (w : Bits (n+n) l) :
    let v := carry T z d g
    let out := (dispatch J L T M).run ((w,encode J L F o.1 R z w,d),g)
    out.1 = output J L F o R w v ∧ out.2 + fund M (current v).A ≤
      300+queryTime n r h l+piv g*perPivot M+
        fund M z.A := by
  rcases g with (g | (u | (⟨e,u⟩ | s)))
  · let x : Arguments J r l × Option (Mode n (n+n)) :=
      (((w,encode J L F o.1 R z w,d),.inl g),g)
    obtain ⟨he,ht⟩ := (gotoCode J).spec x
    dsimp only [x] at he ht
    simp only [dispatch,Cmd.run,Atom.ticks,addCost,he,piv,zero_mul]
    cases g <;> dsimp only [carry,output,current] <;> exact ⟨rfl,by omega⟩
  · let x : After1 J r l × Ask n (n+n) :=
      ((((w,encode J L F o.1 R z w,d),.inr (.inl u)),.inl u),u)
    obtain ⟨he,ht⟩ := (missCode J).spec x
    simp only [dispatch,Cmd.run,Atom.ticks,addCost]
    refine ⟨he.trans ?_,?_⟩
    · dsimp only [x,output,carry]
      rw [removeI_eq J hz hv hg.1]
    · dsimp only [x] at ht
      dsimp only [carry,current,lowered,Thin.A,piv]
      rw [zero_mul]; omega
  · let x : After2 J r l × Fin (n+n) × Ask n (n+n) :=
      (((((w,encode J L F o.1 R z w,d),.inr (.inr (.inl (e,u)))),.inr (.inl (e,u))),
        .inl (e,u)),e,u)
    obtain ⟨he,ht⟩ := (skipCode J).spec x
    simp only [dispatch,Cmd.run,Atom.ticks,addCost]
    refine ⟨he.trans ?_,?_⟩
    · dsimp only [x,output,carry]
      rw [removeE_eq J hz hg]
    · dsimp only [x] at ht
      dsimp only [carry,current,killed,Thin.A,piv]
      rw [zero_mul]; omega
  · let x : After2 J r l × Stack n (n+n) :=
      (((((w,encode J L F o.1 R z w,d),.inr (.inr (.inr s))),.inr (.inr s)),.inr s),s)
    obtain ⟨he,ht⟩ := (extract J).spec x
    obtain ⟨ha,hb⟩ := (saved J).spec x
    dsimp only [x] at he ht ha hb
    simp only [dispatch,Cmd.run,Atom.ticks,addCost,he,ha,carry,output,current,piv]
    obtain ⟨hx,hy⟩ := undo_ok J M R hz hl w s
    rw [hx]
    exact ⟨rfl,by omega⟩

end WLMI.Spine
end

/-! # One search step coupled to the reference trace -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss Skin
open WLMI.Flag (partition untag tag front)
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}
variable (J : Kit K n h)

abbrev StepIn (r l : ℕ) := Env (n+n) l × Job J r l

def askCode (L : ℕ) : Build K (fun x : StepIn J r l =>
    ((x.1.2.2,x.2.1,x.2.2.1),decideMove J L x.1.1 x.1.2.1 x.2.1 x.2.2.2))
    (150+2*queryTime n r h l) := by
  apply Build.limit
  · apply Build.pair
    · scalar
    · apply Build.seq (q := decideCode J L)
        (f := fun z : StepIn J r l => (z.1.1,z.1.2.1,z.2.1,z.2.2.2)); scalar
  · omega

def stepCode (L T : ℕ) (M : Motor K n r h l) : Cmd K (StepIn J r l) (Return J r l) :=
  .seq (askCode J L).program (dispatch J L T M)

def value (L : ℕ) (F : Pairing K n r) (o : Maps n (n+n)) (R : Perm n) (w : Bits (n+n) l) (u : Cursor K n (n+n)) : Job J r l :=
  (encode J L F o.1 R u.1 w,u.2)

def stepRun (L T : ℕ) (M : Motor K n r h l) (p q : Wt (n+n)) (w : Bits (n+n) l) (x : Job J r l) :=
  (stepCode J L T M).run ((p,q,w),x)

def workRate (n r h l : ℕ) := 600+3*queryTime n r h l

variable {u : Mode n (n+n)}

theorem step_ok (M : Motor K n r h l) (hz : Kept L T p o F z) (hl : 0 < L)
    (hf : Free R L z) (hr : Running D (partition K n) p q L T (z.frame,d,u)) :
    let g := ideal L p q z u
    let v := carry T z d g
    Likely (fun w : Bits (n+n) l =>
      let out := stepRun J L T M p q w (value J L F o R w (z,d,u))
      out.1 = output J L F o R w v ∧ out.2 + 3 + fund M (current v).A ≤
        workRate n r h l+piv g*perPivot M+fund M z.A) (risk n) := by
  apply (decide_ok J hz hf hr.valid hr.good u).map
  intro w hw
  have hg := Sparse.fits hr
  obtain ⟨he,ht⟩ := (askCode J L).spec ((p,q,w),value J L F o R w (z,d,u))
  dsimp only [value] at he ht ⊢
  rw [hw] at he
  simp only [stepRun,stepCode,Cmd.run,addCost,he]
  have hd := dispatch_ok J M hz hl R hr.valid hg w
  refine ⟨hd.1,?_⟩
  have hi := hd.2
  unfold workRate; omega

end WLMI.Spine
end

/-! # A bounded loop with a deterministic ideal exit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss Skin
open WLMI.Flag (partition untag tag front)
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}
variable (J : Kit K n h)

variable {u : Mode n (n+n)}

theorem loop_ok (M : Motor K n r h l) (hl : 0 < L) (hz : Kept L T p o F z)
    (hf : Free R L z) (hr : Running D (partition K n) p q L T (z.frame,d,u)) (hk : remaining L (z.frame,d,u) < k) :
    ∃ v : Thin K n (n+n), Kept L T p o F v ∧
    loop (Layer.advance L T p q) k (z.frame,d,u) = Option.some v.frame ∧
    Likely (fun w : Bits (n+n) l =>
      let out := loopRun (stepRun J L T M p q w) k (value J L F o R w (z,d,u))
      out.1 = Option.some (encode J L F o.1 R v w) ∧
      out.2+fund M v.A ≤ 1+k*workRate n r h l+
        pivots L T p q k (z.frame,d,u)*perPivot M+fund M z.A) (k*risk n) := by
  induction k generalizing z d u with
  | zero => omega
  | succ k ih =>
    obtain ⟨ha,hb⟩ := carry_ok (p := p) (q := q) hz.kept hl hr.valid u d
    have hx := step_ok J M hz hl hf hr
    have hy := hz.carry hl (Sparse.fits hr)
    have hy' := hf.carry (T:=T) (Sparse.fits hr)
    dsimp only at hx
    cases he : carry T z d (ideal L p q z u) with
    | inr v =>
      rw [he] at ha hx hy hy'
      change Sum.inr v.frame = _ at ha
      refine ⟨v,hy,by rw [loop,← ha],?_⟩
      apply (hx.loosen (show risk n ≤ (k+1)*risk n from
        Nat.le_mul_of_pos_left _ (by omega))).map
      intro w hw
      rw [loopRun]
      rw [hw.1]
      have ht := hw.2
      dsimp only [output,addCost,current] at ht ⊢
      rw [pivots,← ha,← hb,Nat.succ_mul]
      exact ⟨rfl,by simp only [add_zero]; omega⟩
    | inl c =>
      rcases c with ⟨z',d',u'⟩
      rw [he] at ha hx hy hy'
      change Sum.inl (z'.frame,d',u') = _ at ha
      have hp := hr.progress ha.symm
      have hk' : remaining L (z'.frame,d',u') < k := by have := hp.less; omega
      change Kept L T p o F z' at hy
      obtain ⟨v,hv,hv',hh⟩ := ih hy hy' hp.run hk'
      refine ⟨v,hv,by rw [loop,← ha];exact hv',?_⟩
      rw [Nat.succ_mul k (risk n),Nat.add_comm (k*risk n)]
      apply (hx.and hh).map
      rintro w ⟨hw,hw'⟩
      rw [loopRun,hw.1]
      refine ⟨hw'.1,?_⟩
      have ht := hw.2
      have ht' := hw'.2
      dsimp only [output,addCost,current,value] at ht ht' ⊢
      rw [pivots,← ha,← hb,Nat.succ_mul,add_mul]
      dsimp only
      omega

end WLMI.Spine
end

/-! # Starting a search using only the header and the delayed first matrix -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss Skin
open WLMI.Flag (partition untag tag front)
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}
variable (J : Kit K n h)

def orders (p : Wt (n+n)) (z : Thin K n (n+n)) : Maps n (n+n) :=
  (Ordering.arrange (byRank (K:=K)) (Nat.add_pos_left J.pos _) (p,z.C),
    Ordering.arrange (byRank (K:=K)) J.pos (Sparse.neg z.Y,z.V))

def ranking (v : Card K n) : Perm n :=
  Ordering.arrange (byRank (K:=K)) J.pos (0,v.2.1.2.2.1)

def bound (n : ℕ) := Layer.floor n (n+n)

theorem initial (hz : Honest z.1) (hs : Start D (partition K n) p q T z.frame)
    (hb : z.pair.2.1 = partition K n) (hp : Spans F.1 z.A.1.A) (hx : Spans F.1 z.A.1.out)
    (hc : ∀ e, z.pair.2.2 (untag e).1 ≠ Option.some e →
      ∀ D : Tab K n (n+n), Spans F.1 D → Covers F D e) :
    Kept (bound n) T p (orders J p z) F z ∧ Free (ranking J (card z)) (bound n) z := by
  refine ⟨⟨⟨hz,ranked _ _ _ _,ranked _ _ _ _⟩,hp,hx,?_,?_⟩,ranked _ _ _ _⟩
  · intro e he
    apply hc
    intro h
    have hg : e ∈ picked z.frame.1.2.2 := mem_picked.mpr ⟨_,h⟩
    rw [← hs.valid.same] at hg
    obtain ⟨i,hi⟩ := mem_picked.mp hg
    have ht : z.C e = 0 := (hs.good.pair (i:=i) (j:=(untag e).1) (e:=e) ⟨hi,h⟩).2.2.2
    unfold bound Layer.floor at he; omega
  · intro i e
    change z.pair.2.1 i e ≠ 0 → i = _ ∧ z.pair.2.1 i e = 1
    by_cases he : i = (untag e).1 <;> simp [hb,partition,he]

abbrev InitIn (K : Type) (n r l : ℕ) := Env (n+n) l × Card K n × Pairing K n r

def init (L : ℕ) (x : InitIn K n r l) : Job J r l :=
  let v := x.2.1
  let b := Ordering.arrange (byRank (K:=K)) (Nat.add_pos_left J.pos _) (x.1.1,v.2.2)
  let R := ranking J v
  (save J v (J.race.load (entries R L v.2.1.1.1 v.2.1.2.2.1))
    (memo J L x.2.2 b v.1 v.2.2 x.1.2.2),1,none)

theorem init_eq (F : Pairing K n r) (p q : Wt (n+n)) (L : ℕ) (w : Bits (n+n) l)
    (z : Thin K n (n+n)) :
    init J L ((p,q,w),card z,F) =
      value J L F (orders J p z) (ranking J (card z)) w (z,1,none) := rfl

include J in
theorem height_le : levels (n+n) ≤ h ∧ levels n ≤ h :=
  ⟨(Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr J.tall,
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
      ((Nat.le_add_right _ _).trans J.tall)⟩

def rankingCode : Build K (ranking J) (4000*(h+1)*(n+1)) := by
  apply Build.limit
  · exact (Build.pair (table (f:=fun _ _ => (0:ℝ)) (atom .zero))
      (atom .snd).proj₁.proj₂.proj₂.proj₁).seq (Ordering.arrangeCode byRank J.pos)
  · have ha := Nat.mul_le_mul_right n (height_le J).2; ring_nf at ha ⊢; omega

def setupFee (n r h l : ℕ) := 100000*(n+1)*(r+outer n+1)*(h+1)*(l+1)

def initCode (L : ℕ) : Build K (fun x : InitIn K n r l => init J L x) (setupFee n r h l) := by
  apply Build.limit
  · unfold init; dsimp only
    apply Build.pair
    · apply Build.seq (q:=saveCode J) (f:=fun z : InitIn K n r l =>
        (z.2.1,J.race.load (entries (ranking J z.2.1) L z.2.1.2.1.1.1 z.2.1.2.1.2.2.1),
        memo J L z.2.2 (Ordering.arrange (byRank (K:=K)) (Nat.add_pos_left J.pos _)
          (z.1.1,z.2.1.2.2)) z.2.1.1 z.2.1.2.2 z.1.2.2))
      apply Build.pair
      · scalar
      · apply Build.pair
        · apply Build.seq (q:=(entriesCode L).seq J.race.make)
            (f:=fun z : InitIn K n r l => (ranking J z.2.1,z.2.1.2.1.1.1,z.2.1.2.1.2.2.1))
          apply Build.pair
          · exact (atom .snd).proj₁.seq (rankingCode J)
          · scalar
        · apply Build.seq (q:=memoCode J L) (f:=fun z : InitIn K n r l =>
            (z.1.2.2,Ordering.arrange (byRank (K:=K)) (Nat.add_pos_left J.pos _)
              (z.1.1,z.2.1.2.2),z.2.1.2.2,z.2.2,z.2.1.1))
          apply Build.pair
          · scalar
          · apply Build.pair
            · exact (Build.pair (atom .fst).proj₁ (atom .snd).proj₁.proj₂.proj₂).seq
                (Ordering.arrangeCode byRank (Nat.add_pos_left J.pos _))
            · scalar
    · exact Build.pair (atom .oneNat) (atom .nil)
  · have ha := Nat.mul_le_mul_right n (height_le J).1
    unfold setupFee headerFee buildFee; ring_nf at ha ⊢; omega

end WLMI.Spine
end

/-! # Correctness and cost of the compressed blocking search -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Spine
open Function Finset Gauss Skin
open WLMI.Flag (partition untag tag front)
variable {K : Type} [Field K] {n r k m h l a t : ℕ}
  {i j : Fin n} {e : Fin (n+n)} {A : Pack K n r}
  {D : Tab K n (n+n)} {S : Pair K n (n+n)}

open Model Model.Build Delay MM Sparse Layer LV WLMI.Ordering
variable [DecidableEq K] {L T d : ℕ} {w : Bits (n+n) l}
  {p q : Wt (n+n)} {o : Maps n (n+n)} {z : Thin K n (n+n)} {P : Panel K n r} {F : Pairing K n r}
variable {R : Perm n} {a₀ : Lab n (n+n)} {U : Height n}
variable (J : Kit K n h)

def steps (n : ℕ) := Layer.limit n (n+n)
def roundCode (T : ℕ) (M : Motor K n r h l) : Cmd K (InitIn K n r l) (Option (Cache J r l)) :=
  .repeatUntil (steps n) (initCode J (bound n)).program
    (.seq (.pair (.seq (.atom .fst) (.atom .fst)) (.atom .snd)) (stepCode J (bound n) T M))

def phase (T : ℕ) (M : Motor K n r h l) : Cmd K (InitIn K n r l) (Card K n) :=
  .option (roundCode J T M) (.seq (.atom .snd) (.atom .fst)) (.seq (.atom .snd) (unpackCode J).program)

def phaseFee (n r h l : ℕ) :=
  setupFee n r h l+steps n*(workRate n r h l+4)+headerFee n h+60

def bad (n : ℕ) := steps n * risk n

theorem phase_ok (M : Motor K n r h l) (hz : Honest z.1)
    (hs : Start D (partition K n) p q T z.frame)
    (hb : z.pair.2.1 = partition K n) (hp : Spans F.1 z.A.1.A) (hx : Spans F.1 z.A.1.out)
    (hc : ∀ e, z.pair.2.2 (untag e).1 ≠ Option.some e →
      ∀ D : Tab K n (n+n), Spans F.1 D → Covers F D e) :
    ∃ v : Thin K n (n+n), Honest v.1 ∧
      v.pair.2.1 = partition K n ∧ Spans F.1 v.A.1.A ∧ Spans F.1 v.A.1.out ∧
      Layer.block T p q z.frame = v.frame ∧
    Likely (fun w : Bits (n+n) l =>
      let out := (phase J T M).run ((p,q,w),card z,F)
      out.1 = card v ∧ out.2 + fund M v.A ≤ phaseFee n r h l+
        Layer.count T p q z.frame*perPivot M+fund M z.A) (bad n) := by
  let L := bound n
  let k := steps n
  let o := orders J p z
  let R := ranking J (card z)
  have hr : remaining L (z.frame,1,none) < k := by
    dsimp only [remaining,depth,k,steps,Layer.limit]
    have := live_le L z.frame.2.2.1 z.frame.2.2.2.2
    omega
  have hl : 0 < L := by unfold L bound Layer.floor; omega
  obtain ⟨h₁,h₂⟩ := initial J hz hs hb hp hx hc
  obtain ⟨v,hv,he,hh⟩ := loop_ok J M hl h₁ h₂ hs.running hr
  have hd : Layer.block T p q z.frame = v.frame := by unfold Layer.block; erw [he]; rfl
  have hu := hs.complete.1.valid
  rw [hd] at hu
  refine ⟨v,hv.kept.honest,hv.partition_eq hu,hv.base,hv.live,hd,hh.map ?_⟩
  intro w hw
  let s : Job J r l := value J L F o R w (z,1,none)
  let x : InitIn K n r l := ((p,q,w),card z,F)
  have ha : ((roundCode J T M).run x).1 = Option.some (encode J L F o.1 R v w) ∧
      ((roundCode J T M).run x).2 ≤ setupFee n r h l+1+
        ((loopRun (stepRun J L T M p q w) k s).2+k*4) := by
    have hi := (initCode J L).spec x
    have hj := loop_overhead (stepRun J L T M p q w) 4 k s
    rw [show init J L x = s from init_eq J F p q L w z] at hi
    unfold L at hi
    simp only [roundCode,Cmd.run,Atom.ticks,addCost,hi.1]
    exact ⟨hj.1.trans hw.1,Nat.add_le_add (Nat.add_le_add_right hi.2 1) hj.2⟩
  change ((phase J T M).run x).1 = card v ∧ ((phase J T M).run x).2 + _ ≤ _
  obtain ⟨h₃,ht⟩ := (unpackCode J).spec (encode J L F o.1 R v w)
  simp only [phase,Cmd.run,Atom.ticks,addCost,ha.1,h₃,unpack_eq]
  refine ⟨trivial,?_⟩
  have ht' := hw.2
  have h₄ := ha.2
  unfold phaseFee Layer.count
  rw [mul_add (steps n)]
  dsimp only [s,o,R,k,L,bound,steps] at h₄ ht' ht ⊢
  omega

end WLMI.Spine
end
