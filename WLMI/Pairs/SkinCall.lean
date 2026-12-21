import WLMI.Pairs.SkinStart

/-! # Compiling the two changes between paired and mixed coordinates -/
noncomputable section
namespace WLMI.Skin
open Model Model.Build Matrix Gauss WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n r m t : ℕ}

abbrev BaseIn (K : Type) (n r : ℕ) := Pack K n r × Colors n × Vec K n × Vec (Fin n) r

def setupCode (T : Kit K n r t) :
    Build K (fun z : BaseIn K n r => setup z.1 z.2.1 z.2.2.1 z.2.2.2) (4000*t) := by
  let z := atom (.copy (X:=BaseIn K n r)) (K:=K)
  let a := z.proj₁
  let b := z.proj₂.proj₁
  let y := z.proj₂.proj₂.proj₁
  let f := z.proj₂.proj₂.proj₂
  let p : Build K (fun z : BaseIn K n r => diffCoef z.1 z.2.1 z.2.2.1)
      (1+n*100) := by
    apply Build.limit
    · unfold diffCoef; apply table; apply branch
      · chrom
      · exact atom .kone
      · chrom
    · norm_num; omega
  let q := (pair a.proj₁ (pair (f.seq Wood.colsCode)
    (pair ((pair a.proj₂.proj₁ p).seq Wood.scaleCode)
      (((pair f b).seq Wood.mapCode).seq Wood.negCode)))).seq T.two
  apply Build.limit
  · apply share (p:=q)
      (g:=fun z : BaseIn K n r => fun w : Mat K n r × Mat K n r =>
        (w.1,z.1.2.1,w.2,z.2.2.2,z.2.1,fun i => if z.2.1 i then z.1.2.2 i else z.2.2.1 i))
    apply pair
    · chrom
    · apply pair
      · chrom
      · apply pair
        · chrom
        · apply pair
          · chrom
          · apply pair
            · chrom
            · apply table; chrom
  · have h := T.base
    norm_num; ring_nf at h ⊢; omega

def rebaseCode (T : Kit K n r t) : Build K (fun z : Board K n r × Vec K n =>
    z.1.rebase z.2) (4000*t) := by
  let z := atom (.copy (X:=Board K n r × Vec K n)) (K:=K)
  let a := z.proj₁
  let f := a.proj₂.proj₂.proj₂.proj₁
  let b := a.proj₂.proj₂.proj₂.proj₂.proj₁
  let v : Build K (fun z : Board K n r × Vec K n => z.2-z.1.beta)
      (1+n*100) := by
    apply Build.limit
    · apply table
      simp only [Pi.sub_apply,Board.beta]; chrom
    · ring_nf; omega
  let q := (pair a.proj₁ (pair (minus a.proj₂.proj₂.proj₁ (f.seq Wood.colsCode))
    (pair ((pair a.proj₂.proj₁ v).seq Wood.scaleCode) ((pair f b).seq Wood.mapCode)))).seq T.two
  apply Build.limit
  · exact pair q.proj₁ (pair a.proj₂.proj₁ z.proj₂)
  · have h := T.base
    ring_nf at h ⊢; omega

def planCode (T : Kit K (n+m) r t) (i : Fin (n+m)) :
    Build K (fun z : Pack K (n+m) r × Colors n × Vec K m =>
      plan i z.1 z.2.1 z.2.2) (5000*t) := by
  let f := (pair (atom (.snd (X:=Pack K (n+m) r) (Y:=Colors n × Vec K m)) (K:=K)).proj₁
    (table (f:=fun _ (_ : Fin m) => false) (atom .no))).seq (catCode n m)
  let v := (pair (table (f:=fun _ (_ : Fin n) => (0:K)) (atom (.kzero) (K:=K)))
    (atom (.snd (X:=Pack K (n+m) r) (Y:=Colors n × Vec K m))).proj₂).seq (catCode n m)
  apply Build.limit
  · exact (pair (atom .fst) (pair f (pair v
      ((pair (table (f:=fun _ (j : Fin (n+m)) => j) (atom .snd)) f).seq (Normalize.packCode i))))).seq (setupCode T)
  · have h := T.base
    ring_nf at h ⊢; omega

end WLMI.Skin
end

/-! # Cost of visibility and of filtering both factors -/
noncomputable section
namespace WLMI.Skin
open Model Model.Build Matrix Gauss WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n r m t : ℕ}

def focusCode : Build K (fun z : Mat K n r × Wt r => focus z.1 z.2)
    (250*(n+1)*(r+1)) := by
  apply Build.limit
  · unfold focus
    apply table
    apply Build.seq (q:=peakCode)
      (f:=fun z : (Mat K n r × Wt r) × Fin n => fun j =>
        if z.1.1 z.2 j = 0 then 0 else z.1.2 j)
    apply table
    chrom
  · norm_num; ring_nf; omega

def reachCode (T : Kit K (n+m) r t) :
    Build K (fun z : Mat K (n+m) r × Mat K r (n+m) × Wt n =>
      (reach T.lens z.1 z.2.1 z.2.2 : Wt m)) (700*t) := by
  let v := atom (.snd (X:=Mat K (n+m) r) (Y:=Mat K r (n+m) × Wt n)) (K:=K)
  let q := (pair v.proj₁ ((pair v.proj₂ (table (f:=fun _ (_ : Fin m) => (0:ℝ))
      (atom .zero))).seq (catCode n m))).seq T.lens.code
  apply Build.limit
  · apply share (p:=q)
      (g:=fun z : Mat K (n+m) r × Mat K r (n+m) × Wt n =>
        fun U : Sq K r × Wt r => (tailV (focus (z.1*U.1) U.2) : Wt m))
    exact ((pair (times T.front (atom .fst).proj₁ (atom .snd).proj₁)
      (atom .snd).proj₂).seq focusCode).seq tailCode
  · have h := T.base
    ring_nf at h ⊢; omega

def redCode : Build K (@Board.rd n) (100*(n+1)) := by
  apply Build.limit
  · unfold Board.rd; apply table; chrom
  · omega
def blueCode : Build K (@Board.bl n) (100*(n+1)) := by
  apply Build.limit
  · unfold Board.bl; apply table; chrom
  · omega

def linkCode : Build K (fun C : Board K (n+m) r => C.link)
    (2100*(n+m+1)*(r+1)) := by
  apply Build.limit
  · exact (pair (atom .snd).proj₂.proj₂.proj₁ (atom .snd).proj₂.proj₂.proj₂.proj₁).seq Wood.mapCode
  · ring_nf; omega

def maxCode : Build K (fun z : Wt n × Wt n => fun i => max (z.1 i) (z.2 i))
    (200*(n+1)) := by
  apply Build.limit
  · apply table; simp only [max_def]; chrom
  · norm_num; omega

def seeCode (T : Kit K (n+m) r t) :
    Build K (fun z : Board K (n+m) r × Price n => (see T.lens z.1 z.2 : Wt m)) (5000*t) := by
  let a := atom (.fst (X:=Board K (n+m) r) (Y:=Price n)) (K:=K)
  let p := (pair a.proj₁ (pair a.proj₂.proj₁ ((atom .snd).seq redCode))).seq (reachCode T)
  let q := (pair a.proj₂.proj₂.proj₁ (pair (a.seq linkCode) ((atom .snd).seq blueCode))).seq (reachCode T)
  apply Build.limit
  · exact (pair p q).seq maxCode
  · have h := T.base
    ring_nf at h ⊢; omega

def maskCode : Build K (fun z : Mat K n m × Wt n × Wt m => cut z.1 z.2.1 z.2.2)
    (250*(n+1)*(m+1)) := by
  apply Build.limit
  · apply fill
    simp only [cut_apply]
    chrom
  · norm_num; ring_nf; omega

abbrev TrimIn (K : Type) (n r : ℕ) := Board K n r × Wt n × Price n × Sq K r × Wt r

def clipCode (T : Kit K n r t) :
    Build K (fun z : TrimIn K n r => z.1.trim z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (2500*t) := by
  let a := atom (.fst (X:=Board K n r) (Y:=Wt n × Price n × Sq K r × Wt r)) (K:=K)
  let v := atom (.snd (X:=Board K n r) (Y:=Wt n × Price n × Sq K r × Wt r)) (K:=K)
  let p := v.proj₁
  let z := v.proj₂.proj₁
  let M := v.proj₂.proj₂.proj₁
  let w := v.proj₂.proj₂.proj₂
  let x := (pair (times T.front a.proj₁ M) (pair p w)).seq maskCode
  let y := (pair (times T.back (M.seq T.invert) a.proj₂.proj₁)
    (pair w (z.seq redCode))).seq maskCode
  let u : Build K (fun z : TrimIn K n r => Board.bl z.2.2.1 ∘ z.1.slots)
      (1+r*200) := by
    apply Build.limit
    · apply table; simp only [Function.comp_apply,Board.bl,Board.slots]; chrom
    · omega
  apply Build.limit
  · exact pair x (pair y (pair ((pair a.proj₂.proj₂.proj₁ (pair p u)).seq maskCode)
      (pair a.proj₂.proj₂.proj₂.proj₁ (pair a.proj₂.proj₂.proj₂.proj₂.proj₁
        (show Build K (fun z : TrimIn K n r => fun j => if Board.bl z.2.2.1 j = Board.rd z.2.2.1 j
            then z.1.beta j else 0) (1+n*300) from by
          apply Build.limit
          · apply table; simp only [Board.bl,Board.rd,Board.beta]; chrom
          · norm_num; omega)))))
  · have h := T.base
    ring_nf at h ⊢; omega

end WLMI.Skin
end

/-! # Charging each step of a return from a smaller set of pairs -/
noncomputable section
namespace WLMI.Skin
open Model Model.Build Matrix Gauss WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n r m t u : ℕ}

abbrev Lookup (K : Type) [Field K] [DecidableEq K] (n m u : ℕ) :=
  Build K (fun z : Memo n × Wt m => extended z.1 z.2) u

abbrev ShapeIn (K : Type) (n m r : ℕ) := Board K (n+m) r × FullIn n m

variable (T : Kit K (n+m) r t) (U : Lookup K n m u)

def shapeCode (U : Lookup K n m u) : Build K (fun z : ShapeIn K n m r =>
    shape T.lens z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) (20000*t+u) := by
  let z := atom (.snd (X:=Board K (n+m) r) (Y:=FullIn n m)) (K:=K)
  let l := z.proj₂.proj₂.proj₂.proj₁
  let v := pair z.proj₁ l
  let s := (pair z.proj₁.proj₂.proj₁ l).seq stretchCode
  let f := (pair (atom .fst).proj₂.proj₁ (s.seq redCode)).seq T.lens.code
  let c := (pair (atom .fst) (pair (v.seq rowCode) (pair s f))).seq (clipCode T)
  apply Build.limit
  · exact pair c (pair s (pair (v.seq U) (z.seq fullZCode)))
  · have h := T.base
    ring_nf at h ⊢; omega

abbrev RiseIn (K : Type) (n m r : ℕ) :=
  Pack K (n+m) r × Memo n × Wt (n+m) × Colors (n+m) × ℝ × ℝ × Vec K m

def riseCode (U : Lookup K n m u) (i : Fin (n+m)) :
    Build K (fun z : RiseIn K n m r =>
      rise T.lens i z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
      (65000*t+u) := by
  let a := atom (.copy (X:=RiseIn K n m r)) (K:=K)
  let b := a.proj₂.proj₁
  let w := a.proj₂.proj₂.proj₁
  let h := a.proj₂.proj₂.proj₂.proj₁.seq (headCode (m:=m))
  let c := a.proj₂.proj₂.proj₂.proj₂.proj₁
  let e := a.proj₂.proj₂.proj₂.proj₂.proj₂.proj₁
  let v := a.proj₂.proj₂.proj₂.proj₂.proj₂.proj₂
  let f := (pair a.proj₁ (pair b.proj₁ v)).seq (planCode T i)
  let g := (pair a.proj₁ (pair h v)).seq (planCode T i)
  let o := (pair h (pair b.proj₂.proj₁ (pair b.proj₂.proj₂.proj₂ (pair c e)))).seq touchCode
  let y := (pair g o).seq (seeCode T)
  let l := (pair f b.proj₂.proj₁).seq (seeCode T)
  apply Build.limit
  · exact (pair f (pair b (pair w (pair c (pair l y))))).seq (shapeCode T U)
  · have h := T.base
    ring_nf at h ⊢; omega

def narrowCode (T : Kit K n r t) : Build K (fun z : Panel K n r × Vec K n =>
    narrow z.1 z.2) (4200*t) := by
  apply Build.limit
  · exact pair ((pair (atom .fst).proj₁ (atom .snd)).seq (rebaseCode T)) (atom .fst).proj₂
  · have h := T.base; ring_nf at h ⊢; omega

def renewCode (T : Kit K n r t) : Build K (fun z : Pack K n r × Vec K n =>
    renew z.1 z.2) (2500*t) := by
  let z := atom (.fst (X:=Pack K n r) (Y:=Vec K n)) (K:=K)
  let u : Build K (fun z : Pack K n r × Vec K n => z.2-z.1.2.2) (1+n*60) := by
    apply Build.limit
    · apply table; simp only [Pi.sub_apply]; chrom
    · omega
  apply Build.limit
  · exact pair ((pair z.proj₁ ((pair z.proj₂.proj₁ u).seq Wood.scaleCode)).seq
      (Wood.duoCode T.front T.inner T.invert)) (pair z.proj₂.proj₁ (atom .snd))
  · have h := T.base
    ring_nf at h ⊢; omega

def restrictCode : Build K (fun z : Pack K n r × Vec (Fin n) m =>
    restrict z.1 z.2) (250*(m+1)*(r+1)) := by
  apply Build.limit
  · unfold restrict
    apply pair
    · apply fill
      simp only [submatrix_apply,id_eq]; chrom
    · apply pair
      · apply fill
        simp only [submatrix_apply,id_eq]; chrom
      · apply table; simp only [Function.comp_apply]; chrom
  · ring_nf; omega

def first (A : Pack K (n+m) r) (x : Vec K (n+m)) : Pack K n r :=
  restrict (renew A x) (lo m)

def firstCode : Build K (fun z : Pack K (n+m) r × Vec K (n+m) =>
    (first z.1 z.2 : Pack K n r)) (3000*t) := by
  apply Build.limit
  · exact (pair (renewCode T) (table ((atom .snd).seq (loV m)))).seq restrictCode
  · have h := T.base
    ring_nf at h ⊢; omega

end WLMI.Skin
end

/-! # Costed random projection and two independent evaluations on the return path -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin
open Model Model.Build Matrix WLMI.Flag LV Function
variable {K S : Type} [Field K] [DecidableEq K] [Fintype S] {n m r t u l q e : ℕ}
  {A : Pack K (n+m) r} {a h : Colors (n+m)} {v : S → K} {s : Alphabet K l}

theorem first_eq {x : Vec K (n+m)} (hx : (gross (view A) x).det ≠ 0) :
    view (first A x) = (quotient (view A) x : Family K n) := by
  ext i j
  unfold first
  have hi : Injective (@lo n m) := Fin.castAdd_injective n m
  rw [view_restrict _ hi,renew_ok hx]
  rfl

theorem first_ok (hv : Injective v) (ha : law (view A) (pick a)) :
    Usually (Fintype.card S) (fun y : Vec S (n+m) =>
      Protected (view A) (view (first A (v ∘ y))) a) (firstRisk n m+(n+m)) := by
  have hh := gross_ok hv ha
  rw [Fintype.card_fin] at hh
  apply ((Flag.first_ok (n:=n) (m:=m) hv ha).and hh).map
  rintro y ⟨hy,he⟩
  rwa [first_eq he]

abbrev Ask (K : Type) (n r : ℕ) := Pack K n r × Wt n × Colors n × ℝ
abbrev Message (K : Type) (n r l : ℕ) := Alphabet K l × Ask K n r
abbrev Call (K : Type) [Field K] [DecidableEq K] (n r l : ℕ) :=
  Jet K (Message K n r l) (Memo n)
abbrev Return (K : Type) [Field K] [DecidableEq K] (n r l : ℕ) :=
  Jet K (Message K n r l) (Cut K n r)

def offer (x : Message K (n+m) r l) (v : Vec (Word l) (n+m)) : Message K n r l :=
  (x.1,first x.2.1 (letter x.1 ∘ v),headV x.2.2.1,headV x.2.2.2.1,x.2.2.2.2)

variable (T : Kit K (n+m) r t)

def offerCode : Build K (fun z : Message K (n+m) r l × Vec (Word l) (n+m) =>
      (offer z.1 z.2 : Message K n r l)) (3500*t+100*(n+m)*l) := by
  apply Build.limit
  · let h := atom (.fst (X:=Message K (n+m) r l) (Y:=Vec (Word l) (n+m))) (K:=K)
    let v := (pair h.proj₁ (atom .snd)).seq drawCode
    exact pair h.proj₁ (pair ((pair h.proj₂.proj₁ v).seq (firstCode T))
      (pair (h.proj₂.proj₂.proj₁.seq headCode)
        (pair (h.proj₂.proj₂.proj₂.proj₁.seq headCode) h.proj₂.proj₂.proj₂.proj₂)))
  · have h := T.base; ring_nf at h ⊢; omega

def invited (s : Alphabet K l) (A : Pack K (n+m) r) (a h : Colors (n+m)) (w : Wt (n+m))
    (ρ : ℝ) (y : Message K n r l) :=
  ∃ D : Pack K n r, Protected (view A) (view D) a ∧ y = (s,D,headV w,headV h,ρ)

theorem offer_ok {w : Wt (n+m)} {ρ : ℝ} (hs : Distinct s) (ha : law (view A) (pick a)) :
    (randomize (offerCode T)).Gives l (s,A,w,h,ρ) (firstRisk n m+(n+m))
      (3500*t+100*(n+m)*l) (invited s A a h w ρ) := by
  apply randomize_ok
  exact (first_ok (n:=n) (m:=m) hs ha).map fun _ hx => ⟨_,hx,rfl⟩

abbrev Written (K : Type) (n m r l : ℕ) := Message K (n+m) r l × Memo n

variable (U : Lookup K n m u) (i : Fin (n+m))
def answer (q e : ℕ) (z : Written K n m r l) (v : Vec (Word l) m) :=
  let x := z.1.2
  (z.1.1,rise T.lens i x.1 z.2 x.2.1 x.2.2.1 (2^q*x.2.2.2) (2^e*x.2.2.2) (letter z.1.1 ∘ v))

def answerCode (U : Lookup K n m u) (q e : ℕ) :
    Build K (fun z : Written K n m r l × Vec (Word l) m => answer T i q e z.1 z.2)
      (66000*t+u+100*m*l+20*q+20*e) := by
  apply Build.limit
  · let h := atom (.fst (X:=Written K n m r l) (Y:=Vec (Word l) m)) (K:=K)
    let v := (pair h.proj₁.proj₁ (atom .snd)).seq drawCode
    let x := h.proj₁.proj₂
    let z := x.proj₂.proj₂.proj₂
    exact pair h.proj₁.proj₁ ((pair x.proj₁ (pair h.proj₂ (pair x.proj₂.proj₁
      (pair x.proj₂.proj₂.proj₁ (pair (rt (powerOfTwo q) z)
        (pair (rt (powerOfTwo e) z) v)))))).seq (riseCode T U i))
  · have h := T.base; ring_nf at h ⊢; omega

def keepCode : Build K (fun z : (Alphabet K l × Panel K (n+m) r) × Vec (Word l) (n+m) =>
    narrow z.1.2 (letter z.1.1 ∘ z.2)) (4500*t+100*(n+m)*l) := by
  apply Build.limit
  · exact (pair (atom .fst).proj₂ ((pair (atom .fst).proj₁ (atom .snd)).seq drawCode)).seq (narrowCode T)
  · have h := T.base; ring_nf at h ⊢; omega

def downUp (U : Lookup K n m u) (p : Call K n r l) (q e : ℕ) : Return K (n+m) r l :=
  (((randomize (offerCode T)).link p).carry.link (randomize (answerCode T i U q e))).link
    (randomize (keepCode T))

theorem downUp_cost (p : Call K n r l) (q e : ℕ) :
    (downUp T i U p q e).cost ≤ p.cost+20*(n+m+1)*(l+1) := by
  simp only [downUp,Jet.cost_link,Jet.cost_carry,cost_randomize]; ring_nf; omega

variable {w : Wt (n+m)} {ρ H L M : ℝ} {d : Memo n} {p : Call K n r l} {b c : ℕ}

def partway (s : Alphabet K l) (A : Pack K (n+m) r) (w : Wt (n+m)) (a h : Colors (n+m))
    (F E M : ℝ) (z : Alphabet K l × Panel K (n+m) r) :=
  z.1 = s ∧ Worked (view A) w a h (unpack z.2) F E M

theorem answer_ok (q : ℕ)
    (hs : Distinct s) (ht : m+m < 2^l) (ha : law (view A) (pick a))
    (hd : found (view A) w a h L (2^e*ρ) M d) (hr : 0 ≤ ρ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ ρ) (hm : 2^q*ρ*(2*n:ℝ) ≤ M) :
    (randomize (answerCode T i U q e)).Gives l ((s,A,w,h,ρ),d) (lastRisk n m)
      (66000*t+u+100*m*l+20*q+20*e)
      (partway s A w a h (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ))) := by
  obtain ⟨D,hD,hh⟩ := hd
  apply randomize_ok
  have hn : (Fintype.card (Color (Fin n)) : ℝ) = 2*n := by
    simp only [Color,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have hL := rise_ok T.lens i (h:=h) (w:=w) (C:=2^q*ρ) (v:=letter s) hs
    (by rw [word_card]; exact ht) ha hD hh (by positivity) (by positivity) hr hw (by rw [hn]; exact hm)
  exact hL.map fun _ hu => ⟨rfl,hu⟩

def downWork (n l t u q e : ℕ) := 75000*t+u+300*n*l+20*q+20*e
def downRisk (n : ℕ) := 45*(n+1)^3

set_option maxHeartbeats 640000 in
theorem downUp_ok (q : ℕ)
    (hs : Distinct s) (ht : m+m < 2^l) (ha : Aim (law (view A)) w a H) (hr : 0 ≤ ρ)
    (hw : ∀ j, |tailV (n:=n) (m:=m) w j| ≤ ρ) (hm : 2^q*ρ*(2*n:ℝ) ≤ M)
    (hp : ∀ D : Pack K n r, Aim (law (view D)) (headV (n:=n) (m:=m) w) (headV a) (H+m*ρ) →
      p.Gives l (s,D,headV w,headV h,ρ) b c
        (fun d => Success (law (view D)) (headV w) (headV a) (headV h) d L (2^e*ρ) M)) :
    (downUp T i U p q e).Gives l (s,A,w,h,ρ) (downRisk (n+m)+b) (downWork (n+m) l t u q e+c)
      (fun z => Worked (view A) w a h (showCut z) (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ))) := by
  have hf : ((randomize (offerCode T)).link p).Gives l (s,A,w,h,ρ) (firstRisk n m+(n+m)+b)
      (3500*t+100*(n+m)*l+c+7) (found (view A) w a h L (2^e*ρ) M) := by
    apply (offer_ok T hs ha.live).link
    rintro y ⟨D,hD,rfl⟩
    exact (hp D (hD.aim ha hr hw)).weaken (fun d hd => ⟨view D,hD,hd⟩) le_rfl le_rfl
  have hg := hf.carry.link (q:=randomize (answerCode T i U q e))
    (R:=partway s A w a h (max L ρ) (2^e*ρ+2*ρ) (2^q*ρ-(2^e*ρ+2*ρ))) (b:=lastRisk n m)
    (s:=66000*t+u+100*m*l+20*q+20*e) (by
      rintro ⟨x,d⟩ ⟨hx,hd⟩
      change x = (s,A,w,h,ρ) at hx
      subst x
      exact answer_ok T U i q hs ht ha.live hd hr hw hm)
  apply Jet.Gives.loosen (hg.link (q:=randomize (keepCode T)) (b:=n+m)
    (s:=4500*t+100*(n+m)*l) ?_) _ _
  · rintro ⟨s',z⟩ ⟨hs',hz⟩
    change s' = s at hs'
    subst s'
    apply randomize_ok
    exact narrow_ok hs hz
  · unfold downWork
    have h := T.base
    ring_nf at h ⊢; omega
  · unfold downRisk
    have hx := first_count n m
    have hy := last_count n m
    ring_nf at hx hy ⊢; omega

end WLMI.Skin
end
