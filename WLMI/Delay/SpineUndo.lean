import WLMI.Delay.SpineDecide

/-! # A dead target or row requires logarithmic point updates -/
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

def removeE (s : Cache J r l) (e : Fin (n+n)) (d : ℕ) : Cache J r l :=
  (s.1,(s.2.1.1,s.2.1.2.1,J.col.set s.2.1.2.2 e d),s.2.2.1,
    s.2.2.2.1,Ribbon.erase J.forest s.2.2.2.1.2 s.2.2.2.2 e)

def lowerOne (v : J.row.Data) (d : ℕ) : Option (Fin n) → J.row.Data
  | none => v
  | Option.some j => J.row.set v j d

def removeI (s : Cache J r l) (i : Fin n) (d : ℕ) : Cache J r l :=
  (s.1,(J.row.set s.2.1.1 i d,
    lowerOne J s.2.1.2.1 d ((s.1.1.2.1.1 i).map fun e => (untag e).1),s.2.1.2.2),
    J.race.alter s.2.2.1 i none,s.2.2.2)

theorem removeE_eq (hz : Kept L T p o F z) (hd : d < L) (e : Fin (n+n)) :
    removeE J (encode J L F o.1 R z w) e d = encode J L F o.1 R (killed z e d) w := by
  simp only [removeE,encode,memo,J.col.write,Ribbon.erase_ok _ _ hz.kept.cols.ok,drop hd]; rfl

theorem removeI_eq (hz : Kept L T p o F z) (hv : Valid D (partition K n) z.pair)
    (hd : d < L) (i : Fin n) :
    removeI J (encode J L F o.1 R z w) i d = encode J L F o.1 R (lowered z i d) w := by
  have ha := entries_update R L z.names.1 z.U i (z.names.1 i) d (.inr hd)
  rw [update_eq_self] at ha
  have hb : lowerOne J (J.row.load z.V) d ((z.names.1 i).map fun e => (untag e).1) =
      J.row.load (lower z.names z.V i d) := by
    rw [← hz.mate hv]
    unfold Sparse.lower
    cases mate z.names i <;> simp only [lowerOne,J.row.write]
  simp only [removeI,encode,J.row.write,J.race.set,← ha,hb]
  rfl

abbrev EraseIn (r l : ℕ) (a : ℕ) := Cache J r l × Fin a × ℕ
def removeECode : Build K
    (fun z : EraseIn J r l (n+n) => removeE J z.1 z.2.1 z.2.2) (queryTime n r h l) := by
  apply Build.limit
  · unfold removeE
    apply Build.pair
    · scalar
    · apply Build.pair
      · apply Build.pair
        · scalar
        · apply Build.pair
          · scalar
          · apply Build.seq (q:=J.col.change)
              (f:=fun z : EraseIn J r l (n+n) => (z.1.2.1.2.2,z.2.1,z.2.2)); scalar
      · apply Build.pair
        · scalar
        · apply Build.pair
          · scalar
          · apply Build.seq (q:=Ribbon.eraseCode J.forest) (f:=fun z : EraseIn J r l (n+n) =>
              (z.1.2.2.2.1.2,z.1.2.2.2.2,z.2.1)); scalar
  · unfold queryTime Ribbon.eraseFee width span; ring_nf; omega

def lowerOneCode : Build K (fun z : J.row.Data × ℕ × Option (Fin n) =>
    lowerOne J z.1 z.2.1 z.2.2) (100+100*(h+1)) := by
  apply Build.limit
  · refine' (casesO (K := K) (p:=fun z : J.row.Data × ℕ × Option (Fin n) => z.2.2)
      (f:=fun z => z.1) (g:=fun z i => J.row.set z.1 i z.2.1) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · exact (Build.pair (atom .fst).proj₁ (Build.pair (atom .snd)
        (atom .fst).proj₂.proj₁)).seq J.row.change
    · intro z; cases z.2.2 <;> rfl
  · omega

def removeICode : Build K (fun z : EraseIn J r l n => removeI J z.1 z.2.1 z.2.2)
    (queryTime n r h l) := by
  apply Build.limit
  · unfold removeI
    apply Build.pair
    · scalar
    · apply Build.pair
      · apply Build.pair
        · apply Build.seq (q:=J.row.change)
            (f:=fun z : EraseIn J r l n => (z.1.2.1.1,z.2.1,z.2.2)); scalar
        · apply Build.pair
          · apply Build.seq (q:=lowerOneCode J) (f:=fun z : EraseIn J r l n =>
              (z.1.2.1.2.1,z.2.2,(z.1.1.1.2.1.1 z.2.1).map fun e => (untag e).1))
            apply Build.pair
            · scalar
            · apply Build.pair
              · scalar
              · apply mapO (g:=fun _ e => (untag e).1) <;> chrom
          · scalar
      · apply Build.pair
        · apply Build.seq (q:=J.race.change)
            (f:=fun z : EraseIn J r l n => (z.1.2.2.1,z.2.1,none)); scalar
        · scalar
  · unfold queryTime; ring_nf; omega

end WLMI.Spine
end

/-! # Repack the short header at an actual pivot -/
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

abbrev Card (K : Type) (n : ℕ) := Depot K n × Info n (n+n) × Height (n+n)

def card (z : Thin K n (n+n)) : Card K n := (z.A,z.2)

def unpack (s : Cache J r l) : Card K n :=
  (s.1.1.1,(s.1.1.2.1,s.1.1.2.2,J.row.get s.2.1.1,J.row.get s.2.1.2.1),J.col.get s.2.1.2.2)

theorem unpack_eq (L : ℕ) (F : Pairing K n r) (b : Perm (n+n)) (R : Perm n)
    (z : Thin K n (n+n)) (w : Bits (n+n) l) :
    unpack J (encode J L F b R z w) = card z := by
  simp only [unpack,encode,J.row.read_all,J.col.read_all]; rfl

abbrev Shelf := (Main K n × Lab (n+n) n) × Fields J

def shelf (v : Card K n) : Shelf J :=
  (((v.1,v.2.1.1,v.2.1.2.1),locate v.2.1.1.1),
    J.row.load v.2.1.2.2.1,J.row.load v.2.1.2.2.2,J.col.load v.2.2)

def save (v : Card K n) (H : J.race.Data) (u : Tools J r l) : Cache J r l :=
  ((shelf J v).1,(shelf J v).2,H,u)

def edit (T : ℕ) (v : Card K n) (b : Move n (n+n)) : Card K n :=
  (Delay.next v.1 b.1.1 b.1.2.2,changeInfo T v.2.1 b.1.1 b.1.2.1 b.1.2.2 b.2,update v.2.2 b.1.2.2 0)

def renew (L : ℕ) (w : Bits (n+n) l) (s : Cache J r l) (v : Card K n)
    (i : Fin n) (e : Fin (n+n)) : Tools J r l :=
  let b := s.2.2.2.1.2
  if last s.1.1.1.2.1 then memo J L s.2.2.2.1.1 b v.1 v.2.2 w
  else (s.2.2.2.1,Ribbon.plant J.forest w b (Ribbon.erase J.forest b s.2.2.2.2 e)
    (slot r s.1.1.1) (masked L v.2.2 (s.1.1.1.1.A i)))

def commit (L T : ℕ) (w : Bits (n+n) l) (s : Cache J r l) (b : Move n (n+n)) :=
  let v := edit T (unpack J s) b
  save J v (J.race.alter s.2.2.1 b.1.1 none) (renew J L w s v b.1.1 b.1.2.2)

theorem renew_ok (hz : Kept L T p o F z) (hl : 0 < L) (b : Move n (n+n)) :
    renew J L w (encode J L F o.1 R z w) (edit T (card z) b) b.1.1 b.1.2.2 =
      memo J L F o.1 (Delay.next z.A b.1.1 b.1.2.2) (update z.C b.1.2.2 0) w := by
  simp only [renew,encode,memo,edit,card]
  by_cases he : last z.A.2.1 = true
  · erw [ite_eq_left he]
  · erw [ite_eq_right he]
    rw [Ribbon.erase_ok _ _ hz.kept.cols.ok,drop hl,Ribbon.plant_ok]
    erw [localized he]

theorem commit_eq (hz : Kept L T p o F z) (hl : 0 < L) (R : Perm n) (w : Bits (n+n) l)
    (i j : Fin n) (e : Fin (n+n)) (v : Option (Fin n)) :
    commit J L T w (encode J L F o.1 R z w) ((i,j,e),v) =
    encode J L F o.1 R (pushArc T z i j e v) w := by
  unfold commit
  rw [unpack_eq]
  dsimp only
  rw [renew_ok J hz hl (((i,j,e),v))]
  have ha := entries_update R L z.names.1 z.U i (Option.some e) T (.inl (by simp))
  simp only [save,encode,J.race.set,← ha]; rfl

def headerFee (n h : ℕ) := 5000*(n+1)*(h+1)
def unpackCode : Build K (fun s : Cache J r l => unpack J s) (headerFee n h) := by
  apply Build.limit
  · unfold unpack
    apply Build.pair
    · scalar
    · apply Build.pair
      · apply Build.pair
        · scalar
        · apply Build.pair
          · scalar
          · exact Build.pair ((atom .snd).proj₁.proj₁.seq J.row.unload)
              ((atom .snd).proj₁.proj₂.proj₁.seq J.row.unload)
      · exact (atom .snd).proj₁.proj₂.proj₂.seq J.col.unload
  · unfold headerFee; ring_nf; omega

def shelfCode : Build K (shelf J) (headerFee n h) := by
  apply Build.limit
  · unfold shelf
    apply Build.pair
    · apply Build.pair
      · scalar
      · exact (atom .snd).proj₁.proj₁.proj₁.seq
          (Scatter.code (Buffer.balanced h (by have := J.pos; omega) J.tall))
    · exact Build.pair ((atom .snd).proj₁.proj₂.proj₂.proj₁.seq J.row.make)
        (Build.pair ((atom .snd).proj₁.proj₂.proj₂.proj₂.seq J.row.make)
          ((atom .snd).proj₂.seq J.col.make))
  · unfold headerFee Scatter.cost; ring_nf; omega

def saveCode : Build K (fun x : Card K n × J.race.Data × Tools J r l =>
    save J x.1 x.2.1 x.2.2) (50+2*headerFee n h) := by
  apply Build.limit
  · exact Build.pair ((atom .fst).seq (shelfCode J)).proj₁
      (Build.pair ((atom .fst).seq (shelfCode J)).proj₂ (atom .snd))
  · omega

end WLMI.Spine
end

/-! # Charging for a new coordinate and for an occasional full rebuild -/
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

def maskCode (L : ℕ) : Build K
    (fun z : Height (n+n) × Delay.Vec K (n+n) => masked L z.1 z.2) (10+150*n) := by
  apply Build.limit
  · apply table; unfold masked
    apply Build.cond
    · apply natLE (natural L); scalar
    · scalar
    · exact atom .kzero
  · norm_num; ring_nf; omega

abbrev GridIn (K : Type) (n r : ℕ) := Height (n+n) × Pairing K n r × Depot K n
def gridCode (L : ℕ) : Build K
    (fun z : GridIn K n r => grid L z.1 z.2.1 z.2.2)
      (20000*(n+1)*(r+outer n+1)) := by
  apply Build.limit
  · apply share (f:=fun z : GridIn K n r => full z.2.1 z.2.2.1)
      (g:=fun z M j => masked L z.1 (M j))
    · exact (Build.pair (atom .snd).proj₁ (atom .snd).proj₂.proj₁).seq fullCode
    · apply table
      exact (Build.pair (atom .fst).proj₁.proj₁
        (Build.read (atom .fst).proj₂ (atom .snd))).seq (maskCode L)
  · unfold allTime span; ring_nf; omega

abbrev MemoIn (K : Type) (n r l : ℕ) := Bits (n+n) l × Perm (n+n) × GridIn K n r
def buildFee (n r h l : ℕ) := 30000*(n+1)*(r+outer n+1)*(h+1)*(l+1)

def memoCode (L : ℕ) : Build K (fun z : MemoIn K n r l =>
    memo J L z.2.2.2.1 z.2.1 z.2.2.2.2 z.2.2.1 z.1) (buildFee n r h l) := by
  apply Build.limit
  · unfold memo
    apply Build.pair
    · scalar
    · exact (Build.pair (atom .fst) (Build.pair (atom .snd).proj₁
        ((atom .snd).proj₂.seq (gridCode L)))).seq (Ribbon.loadCode J.forest)
  · unfold buildFee Ribbon.loadFee width span; ring_nf; omega

abbrev RenewIn (r l : ℕ) := Bits (n+n) l × Cache J r l × Card K n × Fin n × Fin (n+n)
def light (n r h l : ℕ) := 10000*(n+r+outer n+1)*(h+1)*(l+1)

def plantCode (L : ℕ) : Build K (fun z : RenewIn J r l =>
    (z.2.1.2.2.2.1,Ribbon.plant J.forest z.1 z.2.1.2.2.2.1.2
      (Ribbon.erase J.forest z.2.1.2.2.2.1.2 z.2.1.2.2.2.2 z.2.2.2.2)
      (slot r z.2.1.1.1.1) (masked L z.2.2.1.2.2 (z.2.1.1.1.1.1.A z.2.2.2.1))))
      (light n r h l) := by
  apply Build.limit
  · apply Build.pair
    · scalar
    · apply Build.seq (q:=Ribbon.plantCode J.forest)
        (f:=fun z : RenewIn J r l => (z.1,z.2.1.2.2.2.1.2,
          Ribbon.erase J.forest z.2.1.2.2.2.1.2 z.2.1.2.2.2.2 z.2.2.2.2,
          slot r z.2.1.1.1.1,masked L z.2.2.1.2.2 (z.2.1.1.1.1.1.A z.2.2.2.1)))
      apply Build.pair
      · scalar
      · apply Build.pair
        · scalar
        · apply Build.pair
          · apply Build.seq (q:=Ribbon.eraseCode J.forest) (f:=fun z : RenewIn J r l =>
              (z.2.1.2.2.2.1.2,z.2.1.2.2.2.2,z.2.2.2.2)); scalar
          · apply Build.pair
            · unfold slot; exact (atom .snd).proj₁.proj₁.proj₁.proj₁.proj₂.proj₁.seq (atom .back)
            · apply Build.seq (q:=maskCode L) (f:=fun z : RenewIn J r l =>
                (z.2.2.1.2.2,z.2.1.1.1.1.1.A z.2.2.2.1))
              unfold Box.A; scalar
  · unfold light Ribbon.plantFee Ribbon.eraseFee width span; ring_nf; omega

def renewPrice (r h l : ℕ) (v : Depot K n) :=
  250+light n r h l+(if last v.2.1 then buildFee n r h l else 0)

def renewCode (L : ℕ) : Meter K (fun z : RenewIn J r l =>
    renew J L z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun z => renewPrice r h l z.2.1.1.1.1) := by
  let c : Build K (fun z : RenewIn J r l => (z.1,z.2.1.2.2.2.1.2,
      z.2.2.1.2.2,z.2.1.2.2.2.1.1,z.2.2.1.1)) 150 := by
    apply Build.limit; scalar; decide
  apply (Meter.branch ((atom .snd).proj₁.proj₁.proj₁.proj₁.seq firstTest)
    (c.seq (memoCode J L)).meter (plantCode J L).meter).weaken
  intro z; unfold renewPrice; split <;> omega

end WLMI.Spine
end

/-! # Accounting for a pivot using both levels of the delay clock -/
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

structure Motor (K : Type) [Field K] [DecidableEq K] (n r h l : ℕ) where
  checkpoint : ℕ
  flush : ℕ
  rate : ℕ
  code : Meter K (fun z : Depot K n × Fin n × Fin (n+n) => Delay.next z.1 z.2.1 z.2.2)
    (fun z => baseFee (outer n) (inner n)+fee z.1 checkpoint flush)
  small : checkpoint ≤ inner n * rate
  large : flush+buildFee n r h l ≤ outer n * rate

variable (M : Motor K n r h l)

def fund (v : Depot K n) := credit v M.rate M.rate
def due (v : Depot K n) := baseFee (outer n) (inner n)+fee v M.checkpoint M.flush
def pivotCost (v : Depot K n) := due M v + 6*headerFee n h + renewPrice r h l v
def perPivot := baseFee (outer n) (inner n)+6*headerFee n h+500+light n r h l+2*M.rate

theorem charge (v : Depot K n) (i : Fin n) (e : Fin (n+n)) :
    pivotCost M v + 100 + fund M (Delay.next v i e) ≤ perPivot M + fund M v := by
  have ht := amortize v i e M.small M.large
  rw [← Delay.extra] at ht
  unfold pivotCost due renewPrice perPivot fund
  omega

abbrev Edit (K : Type) (n : ℕ) := Card K n × Move n (n+n)
def editCode (T : ℕ) :
    Meter K (fun z : Edit K n => edit T z.1 z.2) (fun z => due M z.1.1+headerFee n h) := by
  let p : Build K (fun z : Edit K n => (z.1.1,z.2.1.1,z.2.1.2.2)) 40 := by
    apply Build.limit; scalar; decide
  let q : Build K (fun z : Edit K n => (z.1.2.1,z.2)) 12 := by
    apply Build.limit; scalar; decide
  let f : Build K (fun z : Edit K n => update z.1.2.2 z.2.1.2.2 0)
      (100+200*n) := by
    apply Build.limit
    · apply Build.replace <;> scalar
    · omega
  apply ((p.meter.seq M.code).pair (((q.seq (infoCode T)).pair f).meter)).weaken
  intro z
  unfold due headerFee; ring_nf; omega

abbrev CommitIn (r l : ℕ) := (Bits (n+n) l × Cache J r l) × Move n (n+n)
abbrev Second (r l : ℕ) := CommitIn J r l × Card K n

def finishCode (L : ℕ) : Meter K (fun z : Second J r l =>
    save J z.2 (J.race.alter z.1.1.2.2.2.1 z.1.2.1.1 none)
      (renew J L z.1.1.1 z.1.1.2 z.2 z.1.2.1.1 z.1.2.1.2.2))
    (fun z => 3*headerFee n h+renewPrice r h l z.1.1.2.1.1.1) := by
  let p : Build K (fun z : Second J r l => (z.1.1.1,z.1.1.2,z.2,z.1.2.1.1,z.1.2.1.2.2))
      100 := by apply Build.limit; scalar; decide
  let q : Build K (fun z : Second J r l => (z.1.1.2.2.2.1,z.1.2.1.1,(none : Cand (Fin n))))
      80 := by apply Build.limit; scalar; decide
  apply (((atom .snd).meter.pair (((q.seq J.race.change).meter).pair
    (p.meter.seq (renewCode J L)))).seq (saveCode J).meter).weaken
  intro z
  unfold headerFee; ring_nf; omega

def commitCode (L T : ℕ) :
    Meter K (fun z : CommitIn J r l => commit J L T z.1.1 z.1.2 z.2)
      (fun z => pivotCost M z.1.2.1.1.1) := by
  let p : Build K (fun z : CommitIn J r l => (unpack J z.1.2,z.2)) (20+headerFee n h) :=
    (((atom .fst).proj₂.seq (unpackCode J)).pair (atom .snd)).limit (by omega)
  apply (((atom .copy).meter.pair (p.meter.seq (editCode M T))).seq (finishCode J L)).weaken
  intro z
  dsimp only [unpack,pivotCost]; unfold headerFee; ring_nf; omega

end WLMI.Spine
end

/-! # Charging each popped arc only once -/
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

abbrev RewindIn (r l : ℕ) := Bits (n+n) l × Stack n (n+n) × Cache J r l
abbrev Pop (r l : ℕ) := RewindIn J r l × Triple n (n+n) × Stack n (n+n) × Cache J r l

def moveOf (s : Pop J r l) : CommitIn J r l :=
  ((s.1.1,s.2.2.2),s.2.1,s.2.2.1.head?.map fun t => t.2.1)

def moveCode : Build K (moveOf (r:=r) (l:=l) J) 75 := by
  apply Build.limit
  · unfold moveOf
    apply Build.pair
    · scalar
    · apply Build.pair
      · scalar
      · apply mapO (g := fun _ (u : Triple n (n+n)) => u.2.1)
        · apply headCode; scalar
        · scalar
  · decide

variable (L T : ℕ) (M : Motor K n r h l)

def popCode : Cmd K (Pop J r l) (Cache J r l) :=
  ((moveCode J).meter.seq (commitCode J M L T)).program

def popRun (x : RewindIn J r l) (g : Triple n (n+n)) (s : Stack n (n+n)) (v : Cache J r l) :=
  (popCode J L T M).run (x,g,s,v)

def undoCode : Cmd K (RewindIn J r l) (Cache J r l) :=
  .unwind (.seq (.atom .snd) (.atom .fst)) (.seq (.atom .snd) (.atom .snd))
    (popCode J L T M)

variable {L T}
variable (R : Perm n)

theorem pop_ok (hz : Kept L T p o F z) (hl : 0 < L) (x : RewindIn J r l)
    (g : Triple n (n+n)) (st : Stack n (n+n)) :
    let v := pushArc T z g.1 g.2.1 g.2.2 (st.head?.map fun t => t.2.1)
    let out := popRun J L T M x g st (encode J L F o.1 R z x.1)
    out.1 = encode J L F o.1 R v x.1 ∧
      out.2 + 3 + fund M v.A ≤ perPivot M + fund M z.A := by
  obtain ⟨he,ht⟩ := ((moveCode J).meter.seq (commitCode J M L T)).spec
    (x,g,st,encode J L F o.1 R z x.1)
  dsimp only [moveOf] at he ht
  refine ⟨he.trans (commit_eq J hz hl R x.1 ..),?_⟩
  have hh := charge M z.A g.1 g.2.2
  exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right ht 3) _)
    ((Nat.add_le_add_right (show 75+pivotCost M z.A+3 ≤ pivotCost M z.A + 100
      by omega) _).trans hh)

theorem unwind_ok (hz : Kept L T p o F z) (hl : 0 < L) (x : RewindIn J r l) (s : Stack n (n+n)) :
    let v := undo T s z
    let out := unwindRun (popRun J L T M x) s (encode J L F o.1 R z x.1)
    out.1 = encode J L F o.1 R v x.1 ∧ out.2 + fund M v.A ≤
      1+s.length*perPivot M+fund M z.A := by
  induction s generalizing z with
  | nil => simp [unwindRun,undo]
  | cons g s ih =>
    rcases g with ⟨i,j,e⟩
    have hx := pop_ok J M R hz hl x (i,j,e) s
    obtain ⟨he,ht⟩ := ih (hz.after hl i j e (s.head?.map fun t => t.2.1))
    dsimp only [unwindRun,addCost,List.length_cons,Nat.succ_mul,undo]
    rw [hx.1]
    refine ⟨he,?_⟩
    have ht' := hx.2
    dsimp only at ht' ⊢
    rw [Nat.succ_mul]; omega

theorem undo_ok (hz : Kept L T p o F z) (hl : 0 < L) (w : Bits (n+n) l) (s : Stack n (n+n)) :
    let v := undo T s z
    let out := (undoCode J L T M).run (w,s,encode J L F o.1 R z w)
    out.1 = encode J L F o.1 R v w ∧ out.2 + fund M v.A ≤
      8+s.length*perPivot M+fund M z.A := by
  have hx := unwind_ok J M R hz hl (w,s,encode J L F o.1 R z w) s
  simp only [undoCode,Cmd.run,Atom.ticks,addCost]
  dsimp only [popRun] at hx
  refine ⟨hx.1,?_⟩
  have ht := hx.2
  rw [Nat.add_assoc (_+1)]
  exact (Nat.add_le_add_left ht 5).trans (by omega)

end WLMI.Spine
end
