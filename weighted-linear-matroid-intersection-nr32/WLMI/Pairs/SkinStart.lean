import WLMI.Pairs.Skin
import WLMI.Algebra.WoodCode

/-! # Building the first pair of factors directly from the two input matrices -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin
open Matrix Function WLMI.Flag Gauss Finset LV
variable {K S : Type} [Field K] {r n : ℕ}
  {A B : Mat K r n} {x : Fin n → K} {b : Fin r → Fin n}

abbrev total (A B : Mat K r n) (x : Fin n → K) := A * diagonal x * Bᵀ
def window (A B : Mat K r n) (x : Fin n → K) :=
  fromBlocks 1 Bᵀ (A*diagonal x) 0
def initial (A B : Mat K r n) (x : Fin n → K) : Pack K n r :=
  (Bᵀ * (total A B x)⁻¹,A,x)

theorem window_ok (h : (window A B x).det ≠ 0) : (total A B x).det ≠ 0 := by
  simp only [window,det_fromBlocks_one₁₁,zero_sub,det_neg] at h
  exact right_ne_zero_of_mul h

theorem switched (A B : Mat K r n) (x : Fin n → K) :
    box (label (Equiv.sumComm _ _) (Border.frame A B))
      (pick (fun _ => false)) x =
    (window A B x).submatrix (Equiv.sumComm _ _) (Equiv.sumComm _ _) := by
  ext i j
  cases i <;> cases j <;> simp [label_apply,mixed,outCol,Flag.inner,outer,pick,hue,Prod.map,
    Border.frame,window,one_apply,mul_diagonal,mul_comm]

theorem likely [Fintype S] {v : S → K} (hv : Injective v) (ha : Reduce.Coordinates A b)
    (hb : Reduce.Coordinates B b) :
    Usually (Fintype.card S) (fun u : Fin n → S => (window A B (v ∘ u)).det ≠ 0) n := by
  let e := Equiv.sumComm (Fin r) (Fin n)
  let R := Border.frame A B
  have hp : project (law (label e R)) (pick (fun _ => false)) := by
    have hh := (label_pick e R _).mpr (Border.start ha hb)
    have he : Border.fixed b ∘ e = cat (fun _ => false) (fun i => Border.fixed b (.inl i)) := by
      funext i; cases i <;> rfl
    rw [he,pick_cat] at hh
    exact ⟨_,hh⟩
  simpa only [e,R,switched,Matrix.det_submatrix_equiv_self,Fintype.card_fin] using possible hv hp

theorem red_init (h : (window A B x).det ≠ 0) :
    red (initial A B x) = colors (child (Border.frame A B) (window A B x)) true := by
  let C := total A B x
  have hv := mul_nonsing_inv C (isUnit_iff_ne_zero.mpr (window_ok h))
  let I := C⁻¹*A
  let H := (fromBlocks (Bᵀ*I) (0 : Mat K n r) (-I) (0 : Sq K r))
  have he : window A B x * H = fromBlocks (0:Sq K n) (0:Mat K n r) A (0:Sq K r) := by
    have hl : A * diagonal x * (Bᵀ * I) = A := by
      rw [← Matrix.mul_assoc]
      change C*(C⁻¹*A) = _
      rw [← Matrix.mul_assoc,hv,Matrix.one_mul]
    simp [H,window,fromBlocks_multiply,hl]
  have hx : H = (window A B x)⁻¹ * fromBlocks (0:Sq K n) (0:Mat K n r) A (0:Sq K r) := by
    rw [← he,← Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mul]
  ext i j
  have hw := congrArg (fun U : Matrix (Slice n r) (Slice n r) K => U (.inl i) (.inl j)) hx
  change (Bᵀ * (C⁻¹*A)) i j = _ at hw
  change (Bᵀ*C⁻¹*A) i j = ((window A B x)⁻¹ * Border.frame A B) (.inl i) (.inl j,true)
  rw [Matrix.mul_assoc,hw]
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Border.frame]

theorem gross_window (A B : Mat K r n) (x : Fin n → K) :
    gross (Border.frame A B) (Sum.elim x 0) = window A B x := by
  ext i j
  cases i <;> cases j <;> simp [gross,Border.frame,window,one_apply,mul_diagonal,mul_comm]

theorem initial_ok (h : (window A B x).det ≠ 0) :
    view (initial A B x) = child (Border.frame A B) (window A B x) := by
  apply view_eq (red_init h)
  have hg := gross_mul (Border.frame A B) (window A B x)⁻¹ (Sum.elim x 0)
  rw [gross_window,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)] at hg
  ext i j
  have hh := congrArg (fun U : Matrix (Slice n r) (Slice n r) K => U (.inl i) (.inl j)) hg
  simp only [one_apply,Sum.inl.injEq] at hh
  rw [one_apply]; exact hh

theorem fixed_law (h : (window A B x).det ≠ 0) (f : Tuple (Fin n)) (a : Colors r) :
    law (view (initial A B x)) f ↔ law (Border.frame A B) (join f a) := by
  have hb : Flag.Border (Border.frame A B) 0 (window A B x) := by
    intro i j
    cases i <;> simp [window,mixed,outCol,outer,Border.frame]
  rw [initial_ok h,hb.kept h]
  suffices box (Border.frame A B) f 0 = cols (Border.frame A B) (join f a) by
    rw [this]; rfl
  ext i j
  cases i <;> cases j <;> simp [mixed,outCol,outer,join,Flag.inner,pick,Border.frame]

end WLMI.Skin
end

/-! # Extracting the original row prices without the fixed columns -/
noncomputable section
namespace WLMI.Skin
open Matrix Function WLMI.Flag Gauss Finset LV
variable {K : Type} [Field K] {r n : ℕ}
  {A B : Mat K r n} {x : Fin n → K} {b : Fin r → Fin n}
  {a : Colors n} {z : Price n} {w : Wt n}

theorem ready (h : (window A B x).det ≠ 0) (ha : Reduce.Coordinates A b)
    (hb : Reduce.Coordinates B b) : ∃ a, law (view (initial A B x)) (pick a) := by
  refine ⟨left (Border.fixed b), (fixed_law h _ (right (Border.fixed b))).mpr ?_⟩
  rw [← pick_cat,cat_eq]
  exact Border.start ha hb

def tall (r : ℕ) (z : Price n) : Wt r := fun _ => Flag.top (fun _ => True) z
def chosen (r : ℕ) (a : Colors n) : Choice (Slice n r) := cat a (fun _ => false)

theorem restore (h : (window A B x).det ≠ 0) (hs : Seal (view (initial A B x)) w a z) :
    Seal (Border.frame A B) (Border.marked w r) (chosen r a) (spread z (tall r z)) := by
  refine ⟨?_,?_,?_⟩
  · rw [chosen,pick_cat]
    exact (fixed_law h _ _).mp hs.live
  · funext i
    cases i with
    | inl j => exact congrFun hs.price j
    | inr j => exact sub_self _
  rintro (i|j) ⟨e|f,c⟩ he
  · apply hs.dom i (e,c)
    apply (fixed_law h _ (fun _ => false)).mpr
    have hh : join (update (pick a) i (e,c)) (fun _ : Fin r => false) =
        update (pick (chosen r a)) (.inl i) (.inl e,c) := by
      funext k
      cases k <;> simp [join,chosen,cat,pick,Flag.inner,outer,update_apply]; split <;> rfl
    rw [hh]; exact he
  · apply False.elim
    apply he
    apply Matrix.det_zero_of_column_eq
      (show (.inl i:Slice n r) ≠ .inr f by simp)
    intro k
    cases k <;> simp [chosen,cat,pick,Border.frame]
  · exact below_top (H:=fun _ => True) (e:=(e,c)) trivial z
  · exact le_rfl

def enumerate (d : Fin n) (r : ℕ) (y : SignedPrice n) := Normalize.pack d r id y.1

def decode (d : Fin n) (r : ℕ) (y : SignedPrice n) : Offer.Witness r n :=
  let f := enumerate d r y
  ((Border.tags f,Border.tags f),fun i => y.2 (f i,true),fun i => -y.2 (f i,false))

open Model Model.Build
variable [DecidableEq K]

def decodeCode (d : Fin n) (r : ℕ) :
    Build K (decode d r) (1000*(n+1)*(r+1)) := by
  apply Build.limit
  · unfold decode
    apply Build.share (f:=enumerate d r)
      (g:=fun y f => ((Border.tags f,Border.tags f),
        fun i => y.2 (f i,true),fun i => -y.2 (f i,false)))
    · exact (pair (Model.Build.table (atom .snd)) (atom .fst)).seq (Normalize.packCode d)
    · apply pair
      · unfold Border.tags
        exact pair (Model.Build.table (Build.some (Build.read (atom .fst).proj₂ (atom .snd))))
          (Model.Build.table (Build.some (Build.read (atom .fst).proj₂ (atom .snd))))
      · apply pair
        · apply Model.Build.table
          exact atColor (atom .fst).proj₁.proj₂
            (pair (Build.read (atom .fst).proj₂ (atom .snd)) (atom .yes))
        · apply Model.Build.table
          exact rn (atColor (atom .fst).proj₁.proj₂
            (pair (Build.read (atom .fst).proj₂ (atom .snd)) (atom .no)))
  · ring_nf; omega

end WLMI.Skin
end

/-! # Constructing the basis for a visibility test -/
noncomputable section
namespace WLMI.Skin
open Model Model.Build Matrix Gauss WLMI.Flag
variable {K : Type} [Field K] [DecidableEq K] {n r t L : ℕ}

def guideCode : Build K (fun z : Mat K r n × Wt n => (guide z.1,zeros z.2 r))
    (1000*(n+r+1)*(r+1)) := by
  apply Build.limit
  · exact pair ((pair (atom .fst) eyeCode).seq Wood.sideCode)
      ((pair (atom .snd) (table (atom .zero))).seq (catCode n r))
  · ring_nf; omega

def selectCost (L n r : ℕ) := Normalize.time L n r

def picker (P : Scheme K (2*(r+r)) L) (hL : 0 < L) (hr : 0 < r) (hn : r ≤ n) :
    Σ f : Tab K r n → Wt n → Normalize.Panel n r,
      (∀ A w e, Normalize.Sees A w (f A w) e) ×'
      Build K (fun z : Normalize.In K r n => f z.1 z.2) (selectCost L n r) := by
  let d : Fin n := ⟨0,hr.trans_le hn⟩
  let E := eliminate P (by omega) (show r ≤ r+r by omega) le_rfl
  let O : Reduce.Sort.Routine K n (r+r) (500*(LV.logR r+1)*(r+r)) :=
    Reduce.Sort.order d (LV.logR r) (by omega) (by
      rw [← two_mul]
      exact Nat.le_pow_clog (by decide) _)
  have hc := (MM.chunks hr hn).1
  have hb := (MM.chunks hr hn).2
  refine ⟨Normalize.select d E O (n/r+1),fun A w => Normalize.select_sees d E O A w hc,
    (Normalize.selectCode d E O).limit ?_⟩
  apply le_trans _ (Normalize.bound_le hL hr hn hb)
  ring_nf; omega

def lens (P : Scheme K (2*(r+r)) L) (hL : 0 < L) (hr : 0 < r) (n : ℕ) :
    Lens K n r (2000*(n+r+1)*(r+1) + selectCost L (n+r) r) := by
  let R := picker P hL hr (show r ≤ n+r by omega)
  let f := fun (A : Mat K r n) (q : Wt n) => R.1 (guide A) (zeros q r)
  refine ⟨fun A q => core A q (f A q),fun A w => core_ok (R.2.1 _ _),?_⟩
  apply Build.limit
  · apply Build.seq (p:=guideCode)
      (g:=fun z : Normalize.In K r (n+r) =>
       (Normalize.minor z.1 (R.1 z.1 z.2),z.2 ∘ R.1 z.1 z.2))
    apply share (p:=R.2.2)
      (g:=fun z : Normalize.In K r (n+r) => fun u : Normalize.Panel (n+r) r =>
        (Normalize.minor z.1 u,z.2 ∘ u))
    apply pair
    · exact (pair (atom .fst).proj₁ (atom .snd)).seq Normalize.minorCode
    · apply table
      simp only [Function.comp_apply]; chrom
  · ring_nf; omega

structure Kit (K : Type) [Field K] [DecidableEq K] (n r t : ℕ) where
  front : MM.Product K n r r t
  back : MM.Product K r n r t
  inner : MM.Product K r r n t
  invert : Build K (fun A : Sq K r => A⁻¹) t
  two : Build K (fun z : Wood.Both K n r r =>
    Wood.pair z.1 z.2.1 z.2.2.1 z.2.2.2) t
  lens : Lens K n r t
  base : (n+r+1)*(r+1) ≤ t

def baseTime (L n r : ℕ) := 1000000*L*(n+r+1)*(r+1)*(LV.logR r+1)

theorem absorb (h : 0 < L) (n r : ℕ) :
    (n+r+1)*(r+1) + (2000*(n+r+1)*(r+1) + selectCost L (n+r) r) +
      3*(1000*(r+r+1)^2+bound L (r+r)) +
      40000*(n+r+1)*(r+1) + 3*((1200+2*L)*(n+(r+r))*(r+r)) ≤ baseTime L n r := by
  have hl : (n+r+1)*(r+1)*(LV.logR r+1) ≤ L*((n+r+1)*(r+1)*(LV.logR r+1)) :=
    Nat.le_mul_of_pos_left _ h
  unfold baseTime selectCost Normalize.time bound level
  rw [show Nat.clog 2 (r+r) = LV.logR r from by rw [LV.logR,two_mul]]
  ring_nf at hl ⊢
  omega

set_option maxRecDepth 5000 in
set_option maxHeartbeats 800000 in
def kit (P : Scheme K (2*(r+r)) L) (hL : 0 < L) (hr : 0 < r) (n : ℕ) :
    Kit K n r (baseTime L n r) := by
  let Q := Fast.wide P (by omega : 0 < r+r) (show r+r ≤ n+(r+r) by omega)
  let R := MM.sandwich P (by omega : 0 < r+r) (show r+r ≤ n+(r+r) by omega)
  let E := eliminate P (by omega : 0 < r+r) le_rfl le_rfl
  let D := eliminate P (by omega : 0 < r+r) (show r ≤ r+r by omega) (show r ≤ r+r by omega)
  let T := lens P hL hr n
  have hh := absorb hL n r
  have hn : n ≤ n+(r+r) := by omega
  have hd : r ≤ r+r := by omega
  have ht : 2000*(n+r+1)*(r+1) + selectCost L (n+r) r ≤ baseTime L n r := by apply le_trans _ hh; ring_nf; omega
  let V := (MM.padProduct le_rfl hn le_rfl Q)
  let W := (MM.padProduct le_rfl le_rfl hn R)
  let u := 10000*(n+r+1)*(r+1)+(1200+2*L)*(n+(r+r))*(r+r)+bound L (r+r)
  let B := Wood.pairCode ((Gauss.tall V).limit (b:=u) (by unfold u; ring_nf; omega))
    (W.limit (by unfold u; ring_nf; omega))
    ((Flag.invCode E).limit (by unfold u; ring_nf; omega))
  refine ⟨(Gauss.tall (MM.padProduct hd hn hd Q)).limit ?_,
    (MM.padProduct hd hn hd Q).limit ?_,(MM.padProduct hd hd hn R).limit ?_,
    (Flag.invCode D).limit ?_,B.limit ?_,⟨T.find,T.ok,T.code.limit ht⟩,?_⟩
  all_goals try unfold u
  all_goals apply le_trans _ hh; ring_nf; omega

end WLMI.Skin
end

/-! # Random initialization and return to the original matrices -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Final
open Function LV Model Model.Build WLMI.Flag Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r R l a t u b v J : ℕ}

def widen (R : ℕ) (A : Pack K n r) : Pack K n R :=
  (MM.resize n R A.1, MM.resize R n A.2.1, A.2.2)

theorem view_widen (hr : r ≤ R) (A : Pack K n r) :
    view (widen R A) = view A := by
  have h : red (widen R A) = red A := by
    ext i j
    have he := congrFun (congrFun (MM.resize_prod (le_refl n) (le_refl n) hr A.1 A.2.1) i) j
    rw [MM.resize_down _ (le_refl n) (le_refl n)] at he
    exact he
  ext i j
  simp only [view,Matrix.of_apply,h]
  rfl

def widenCode (R : ℕ) : Build K (fun A : Pack K n r => widen R A)
    (1000*(n+1)*(R+1)) := by
  apply Build.limit
  · exact pair ((atom .fst).seq (MM.resizeCode n R))
      (pair ((atom .snd).proj₁.seq (MM.resizeCode R n)) (atom .snd).proj₂)
  · ring_nf; omega

def initCode (T : Kit K n r t) : Build K
    (fun z : Mat K r n × Mat K r n × Vec K n => initial z.1 z.2.1 z.2.2) (1000*t) := by
  apply Build.limit
  · let p := atom (.fst (X:=Mat K r n) (Y:=Mat K r n × Vec K n)) (K:=K)
    let q := atom (.snd (X:=Mat K r n) (Y:=Mat K r n × Vec K n)) (K:=K)
    let m := turn q.proj₁
    exact pair (Gauss.times T.front m ((Gauss.times T.inner
      ((pair p q.proj₂).seq Wood.scaleCode) m).seq T.invert)) (pair p q.proj₂)
  · have h := T.base; ring_nf at h ⊢; omega

end WLMI.Skin.Final
end

/-! # Random initialization and return to the original matrices -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Skin.Final
open Function LV Model Model.Build WLMI.Flag Gauss
variable {K : Type} [Field K] [DecidableEq K] {n r R l a t u b v J : ℕ}

abbrev WithAlphabet (K : Type) (r n l : ℕ) := Alphabet K l × WLMI.Input K r n

def Claim (v : WLMI.Input K r n) (y : SignedPrice n) :=
  Seal (Border.frame v.1 v.2.1) (Border.marked v.2.2 r) (chosen r y.1)
    (spread y.2 (tall r y.2))

structure Candidate (K : Type) [Field K] [DecidableEq K] (r n l b t : ℕ) where
  jet : Jet K (WithAlphabet K r n l) (SignedPrice n)
  cost : jet.cost ≤ t
  good : ∀ (z : Alphabet K l) (v : WLMI.Input K r n) (f : Fin r → Fin n), Distinct z →
    Reduce.Coordinates v.1 f → Reduce.Coordinates v.2.1 f →
      jet.Gives l (z,v) b t (Claim v)

def Candidate.limit (C : Candidate K r n l b t) (h : t ≤ u) : Candidate K r n l b u :=
  ⟨C.jet,C.cost.trans h,fun z p f hz ha hb => (C.good z p f hz ha hb).loosen h le_rfl⟩

def openFee (n R t l : ℕ) := 2000*t+2000*(n+1)*(R+1)+200*n*l

def start (R : ℕ) (v : WithAlphabet K r n l) (w : Vec (Word l) n) :=
  (v.1,widen R (initial v.2.1 v.2.2.1 (letter v.1 ∘ w)),v.2.2.2)

def startCode (T : Kit K n r t) (R : ℕ) :
    Build K (fun z : WithAlphabet K r n l × Vec (Word l) n => start R z.1 z.2)
      (openFee n R t l) := by
  apply Build.limit
  · let h := atom (.fst (X:=WithAlphabet K r n l) (Y:=Vec (Word l) n)) (K:=K)
    let x := (pair h.proj₁ (atom .snd)).seq drawCode
    exact pair h.proj₁ (pair (((pair h.proj₂.proj₁
      (pair h.proj₂.proj₂.proj₁ x)).seq (initCode T)).seq (widenCode R)) h.proj₂.proj₂.proj₂)
  · unfold openFee; ring_nf; omega

def Issued (z : Alphabet K l) (v : WLMI.Input K r n)
    (y : Alphabet K l × Pack K n R × Wt n) :=
  ∃ x, (window v.1 v.2.1 x).det ≠ 0 ∧ y = (z,widen R (initial v.1 v.2.1 x),v.2.2)

theorem start_ok (T : Kit K n r t) (R : ℕ) {z : Alphabet K l} {v : WLMI.Input K r n}
    {f : Fin r → Fin n} (hz : Distinct z) (ha : Reduce.Coordinates v.1 f)
    (hb : Reduce.Coordinates v.2.1 f) :
    (randomize (startCode T R)).Gives l (z,v) n (openFee n R t l) (Issued z v) := by
  apply randomize_ok
  exact (likely hz ha hb).map (fun _ h => ⟨_,h,rfl⟩)

end WLMI.Skin.Final
end
