import WLMI.Recursion.Private
import WLMI.Recursion.RepairFactors
import WLMI.Recursion.SkinLoop
import WLMI.Recursion.RepairSew

/-! # At most twice the inner dimension many active classes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {p v : Price n} {C : Finset ℝ} {q : Mask n} {w : Wt n} {r : ℕ}
open Matrix Gauss Skin
variable {K : Type} [Field K] {A : Pack K n r} {a : Colors n} {t u' : ℕ}
  {i j : Fin n} {e : Color (Fin n)}

def witness (A : Pack K n r) (a : Colors n) :=
  chart (view A) (pick a)

variable (ha : law (view A) (pick a))
include ha
theorem selected (i j : Fin n) :
    witness A a i (pick a j) = (1 : Sq K n) i j :=
  congrArg (fun M : Sq K n => M i j) (chart_cols ha)

theorem exists_red (hv : visible A (j,true) = true) : ∃ i, witness A a i (j,true) ≠ 0 := by
  by_contra! h
  obtain ⟨i,hi⟩ := red_col.mp hv
  let G := Flag.cols (view A) (pick a)
  have he : G * witness A a = view A := by
    change G*(G⁻¹*view A) = _
    rw [← Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),Matrix.one_mul]
  apply hi
  change view A i (j,true) = 0
  rw [← he,Matrix.mul_apply]
  simp [h]

theorem exists_other (hv : visible A (i,false) = true) (hi : a i = false) :
    ∃ e, e ≠ pick a i ∧ witness A a i e ≠ 0 := by
  by_contra! h
  let U := (Flag.cols (view A) (pick a))⁻¹
  have hu : U = gross (witness A a) A.2.2 := by
    change U = gross (U*view A) A.2.2
    rw [gross_mul,gross_id,Matrix.mul_one]
  have he (j) : U i j = (1 : Sq K n) i j := by
    have hr : witness A a i (j,true) = 0 := h _ (by simp [pick,hi])
    rw [hu]
    change witness A a i (j,false)+_ = _
    rw [hr]; simp only [mul_zero,add_zero]
    by_cases hj : j = i
    · subst j; simpa [pick,hi] using selected ha i i
    · rw [h _ (by simp [pick,hj]),Matrix.one_apply_ne (Ne.symm hj)]
  obtain ⟨j,hj⟩ := red_row.mp hv
  have ht : (U * view A) i (j,true) = 0 := h _ (by simp [pick,hi])
  simp [Matrix.mul_apply,he,Matrix.one_apply] at ht
  exact hj ht

theorem touch_eq (hp : Aligned (law (view A)) p) (h : witness A a i e ≠ 0) :
    p e = p (pick a i) :=
  ((hp.local_iff ha i e).mp ((exchange ha i e).mp h)).2

omit ha in
theorem panel_matrix (P : Spine.Panel K n r)
    (hP : Spine.Spans P (front (view A))) :
    (Skin.red A).submatrix id P.1 * Matrix.of P.2 = Skin.red A := by
  ext i j
  simpa [front, Copanel.tag1,Matrix.mul_apply] using hP i j

omit ha in
theorem panel_touches {P : Spine.Panel K n r}
    (hP : Spine.Spans P (front (view A))) (hv : witness A a i (j,true) ≠ 0) :
    ∃ k, witness A a i (P.1 k,true) ≠ 0 := by
  by_contra! h
  let U := (Flag.cols (view A) (pick a))⁻¹
  have hv' : (U * Skin.red A) i j ≠ 0 := by
    simpa only [witness,chart,Matrix.mul_apply,view_red,U] using hv
  apply hv'
  rw [← panel_matrix P hP,← Matrix.mul_assoc,Matrix.mul_apply]
  apply sum_eq_zero
  intro k _
  have hz : (U * (Skin.red A).submatrix id P.1) i k = 0 := by
    simpa [witness,chart,Matrix.mul_apply,U] using h k
  rw [hz,zero_mul]

variable [DecidableEq K]

theorem few {P : Spine.Panel K n r} (hP : Spine.Spans P (front (view A)))
    (hp : Aligned (law (view A)) p) :
    ∃ C : Finset ℝ, #C ≤ r+r ∧ ∀ i, visible A i = true → p i ∈ C := by
  let R := univ.image (fun k => p (P.1 k,true))
  let B := (univ.filter fun j => a j = true).image (fun j => p (j,false))
  have hr : #R ≤ r := card_image_le.trans (by simp)
  have hb : #B ≤ r := card_image_le.trans (anchor_small
    (A:=A) (a:=a) (y:=0) (by rw [Recover.anchor_zero]; exact ha))
  have red {i j} (hv : witness A a i (j,true) ≠ 0) : p (pick a i) ∈ R := by
    obtain ⟨k,hk⟩ := panel_touches (a:=a) hP hv
    exact mem_image.mpr ⟨k,mem_univ _,touch_eq ha hp hk⟩
  refine ⟨R ∪ B,(card_union_le ..).trans (Nat.add_le_add hr hb),?_⟩
  rintro ⟨i,c⟩ hv
  cases c
  · cases hi : a i
    · have h' : pick a i = (i,false) := by simp [pick,hi]
      obtain ⟨⟨j,b⟩,he,ht⟩ := exists_other ha hv hi
      rw [← h']
      cases b
      · have hj : a j = true := by
          cases hj : a j
          · have hr' : pick a j = (j,false) := by simp [pick,hj]
            rw [← hr'] at ht he
            rw [selected ha,Matrix.one_apply_ne (show i ≠ j by rintro rfl; contradiction)] at ht
            contradiction
          · rfl
        exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr
          ⟨mem_univ _,hj⟩,touch_eq ha hp ht⟩)
      · exact mem_union_left _ (red ht)
    · exact mem_union_right _ (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
  · obtain ⟨j,hj⟩ := exists_red ha hv
    rw [touch_eq ha hp hj]
    exact mem_union_left _ (red hj)

theorem tight (Q : Copanel.Select K n r t) (hp : Aligned (law (view A)) p) :
    Small (lex p (marker (visible A))) (visible A) (r+r) :=
  ⟨fun _ _ h he => alone h he,
    few ha (Copanel.panel_ok Q A) (aligned A hp)⟩

end WLMI.Survey
end

/-! # Finding all exceptional endpoints by two width-r panels -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {p v : Price n} {C : Finset ℝ} {q : Mask n} {w : Wt n} {r : ℕ}
open Matrix Gauss Skin
variable {K : Type} [Field K] {A : Pack K n r} {a : Colors n} {t u' : ℕ}
  {i j : Fin n} {e : Color (Fin n)}

open Model Model.Build
variable [DecidableEq K] (Q : Copanel.Select K n r t) (U : Skin.Kit K n r u')

def rows (A : Pack K n r) : Mat K n r :=
  A.1 * Normalize.minor A.2.1 (Copanel.redPanel Q A).1

def flags (A : Pack K n r) (i : Fin n) :=
  !Reduce.every (fun k => decide (rows Q A i k = 0))

def swap (A : Pack K n r) : Pack K n r := (A.2.1ᵀ,A.1ᵀ,A.2.2)

theorem rows_eq (A : Pack K n r) :
    rows Q A = (Skin.red A).submatrix id (Copanel.redPanel Q A).1 := by
  ext i j
  simp [rows,Skin.red,Matrix.mul_apply,Normalize.minor]

theorem flags_eq (A : Pack K n r) (i : Fin n) : flags Q A i = true ↔
    ∃ j, Skin.red A i j ≠ 0 := by
  simp only [flags,Bool.not_eq_true',← Bool.not_eq_true,Reduce.every_true,decide_eq_true_eq]
  push Not
  rw [rows_eq]
  constructor
  · rintro ⟨k,hk⟩; exact ⟨_,hk⟩
  · rintro ⟨j,hj⟩
    by_contra! h
    apply hj
    rw [← panel_matrix _ (Copanel.panel_ok Q A),Matrix.mul_apply]
    exact sum_eq_zero (fun k _ => by rw [h,zero_mul])

theorem swap_eq (A : Pack K n r) : Skin.red (swap A) = (Skin.red A)ᵀ := by
  simp [Skin.red,swap]

def flagsCode : Build K (flags Q) (10000*(t+u')) := by
  apply Build.limit
  · let c := Gauss.times U.front (atom .fst)
      ((Build.pair (atom .snd).proj₁ (Copanel.redCode Q U).proj₁).seq Normalize.minorCode)
    apply Build.seq (f:=rows Q) c (g:=fun Y i => !Reduce.every (fun k => decide (Y i k = 0)))
    apply Build.table; apply bn; apply Reduce.everyCode
    apply isZero; apply Gauss.cell <;> chrom
  · have := Q.base; norm_num; ring_nf at *; omega

def swapCode : Build K (@swap n r K) (100*(n+r+1)*(r+1)) := by
  apply Build.limit
  · exact Build.pair (Gauss.turn (atom .snd).proj₁)
      (Build.pair (Gauss.turn (atom .fst)) (atom .snd).proj₂)
  · ring_nf; omega

def visibleCode : Build K (@visible n r K _) (25000*(t+u')) := by
  apply Build.limit
  · let c := flagsCode Q U
    refine' ((Build.pair c (swapCode.seq c)).seq
      (g:=fun (z : (Fin n → Bool) × (Fin n → Bool)) (e : Color (Fin n)) => if e.2 then z.2 e.1 else z.1 e.1) _).equal _
    · apply colorTable; chrom
    · intro A; funext e
      obtain ⟨i,b⟩ := e
      cases b
      · exact Bool.eq_iff_iff.mpr ((flags_eq Q A i).trans red_row.symm)
      · apply Bool.eq_iff_iff.mpr
        exact (flags_eq Q (swap A) i).trans
          (show (∃ j, Skin.red (swap A) i j ≠ 0) ↔ visible A (i,true) = true by
            rw [red_col,swap_eq]; rfl)
  · have := Q.base; norm_num; ring_nf at *; omega

def markerCode : Build K (@marker n) (3000*(n+1)) := by
  apply Build.limit
  · refine' (Build.share (f:=fun _ : Mask n => Far.upto (n+n))
      (g:=fun q v e => if q e then 0 else Far.turnReal v (tag e).val + 1)
      (Far.uptoCode _) _).equal _
    rotate_left 1
    · apply colorTable
      apply branch
      · chrom
      · exact atom .zero
      · exact radd ((Build.pair (atom .fst).proj₂ ((tagC (atom .snd)).seq (atom .val))).seq
          (Far.turnCode _)) (atom .one)
    · intro q; funext e; rw [Far.upto_eq (tag e).isLt.le]; rfl
  · norm_num; ring_nf; omega

def polish (x : Pack K n r × Price n) := (lex x.2 (marker (visible x.1)),visible x.1)
def polishTime (n t u : ℕ) := 30000*(t+u)+Far.priceFee n
def polishCode : Build K (@polish n r K _) (polishTime n t u') := by
  apply Build.limit
  · exact Build.share (f:=fun x : Pack K n r × Price n => visible x.1)
      (g:=fun x q => (lex x.2 (marker q),q)) ((atom .fst).seq (visibleCode Q U))
      (Build.pair ((Build.pair (atom .fst).proj₂ ((atom .snd).seq markerCode)).seq
        (Far.lexCode Q.pos)) (atom .snd))
  · unfold polishTime Far.priceFee; ring_nf; omega

end WLMI.Survey
end

/-! # Selecting a first correction in a large instance -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {p v : Price n} {C : Finset ℝ} {q : Mask n} {w : Wt n} {r : ℕ}
open Matrix Gauss Skin
variable {K : Type} [Field K] {A : Pack K n r} {a : Colors n} {t u' : ℕ}
  {i j : Fin n} {e : Color (Fin n)}

open Model Model.Build
variable [DecidableEq K] (Q : Copanel.Select K n r t) (U : Skin.Kit K n r u')

variable (R : Room n m (r+r) k J l) {P : Policy} {ρ τ : ℝ} {g D N h : ℕ}
open Skin.Split

theorem random {X Y : Type} {x : X} {f : X × Draws n m → Y} {a : ℕ} {V : Y → Prop}
    (B : Build K f a) (h : Usually (2^l) (fun v => V (f (x,v))) b) :
    (randomize B).Gives l x b a V := by
  apply Usually.map h
  intro v hv
  change V (B.program.run (x,v)).1 ∧ (B.program.run (x,v)).2 ≤ a
  exact ⟨(B.spec (x,v)).1.symm ▸ hv,(B.spec (x,v)).2⟩

abbrev First (K : Type) (n r l m : ℕ) := Skin.Split.Round K n r l × Draws n m

def pre (z : First K n r l m) := polish (z.1.1.2.1,z.1.2)
def frontTime (n m J t u : ℕ) := polishTime n t u + sampleTime n m J + 200

variable (hk : k ≤ n)
def initialCode (R : Room n m (r+r) k J l) (hk : k ≤ n) :
    Build K (fun z : First K n r l m =>
      ((pre z).1,(trial (K:=K) R (le_refl k) hk).eval
        (((pre z).1,(pre z).2,z.1.1.2.2.1),z.2))) (frontTime n m J t u') := by
  apply Build.limit
  · apply Build.share (f:=fun z : First K n r l m => pre z) (g:=fun z p =>
      (p.1,(trial (K:=K) R (le_refl k) hk).eval ((p.1,p.2,z.1.1.2.2.1),z.2)))
    · exact (Build.pair (atom .fst).proj₁.proj₂.proj₁ (atom .fst).proj₂).seq (polishCode Q U)
    · exact Build.pair (atom .snd).proj₁
        ((Build.pair (Build.pair (atom .snd).proj₁ (Build.pair (atom .snd).proj₂
          (atom .fst).proj₁.proj₁.proj₂.proj₂.proj₁)) (atom .fst).proj₂).seq (trial R le_rfl hk).code)
  · unfold frontTime; omega

theorem init_ok (a : Colors n) (x : Skin.Split.Round K n r l) (hx : Skin.Split.Normal P a x) :
    (randomize (initialCode Q U R hk)).Gives l x 1 (frontTime n m J t u')
      (fun y => Flat y.1 x.2 ∧ Aligned (law (view x.1.2.1)) y.1 ∧ Fits y.1 x.1.2.2.1 k (128*J) y.2) := by
  have hs : law (view x.1.2.1) (pick a) := hx.2.2.2.live
  have hp : Aligned (law (view x.1.2.1)) x.2 := hx.2.2.1
  apply random
  exact ((trial (K:=K) R le_rfl hk).ok _ _ x.1.2.2.1 (tight hs Q hp)).map
    (fun _ hv => ⟨lex_pre _ _,aligned _ hp,hv⟩)

end WLMI.Survey
end

/-! # A scale chosen with the sampled quantile on the projected instance -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {p v : Price n} {C : Finset ℝ} {q : Mask n} {w : Wt n} {r : ℕ}
open Matrix Gauss Skin
variable {K : Type} [Field K] {A : Pack K n r} {a : Colors n} {t u' : ℕ}
  {i j : Fin n} {e : Color (Fin n)}

open Model Model.Build
variable [DecidableEq K] (Q : Copanel.Select K n r t) (U : Skin.Kit K n r u')

variable (R : Room n m (r+r) k J l) {P : Policy} {ρ τ : ℝ} {g D N h : ℕ}
open Skin.Split

abbrev PlotIn (K : Type) (n r l m : ℕ) := Skin.Split.New K n r l × Draws n m
abbrev Sheet (K : Type) (n r l : ℕ) := Skin.Split.New K n r l × Mask n

def strip (x : Skin.Split.New K n r l) (p : Price n) : Skin.Split.New K n r l :=
  (x.1,x.2.1,x.2.2.1,p,x.2.2.2.2)
def polishNew (x : Skin.Split.New K n r l) : Sheet K n r l :=
  let y := polish (x.2.2.1,x.2.2.2.1)
  (strip x y.1,y.2)

theorem fresh {x : Skin.Split.New K n r l} (hx : Skin.Split.prepared P k a x) :
    Skin.Split.prepared P k a (polishNew x).1 := by
  obtain ⟨⟨⟨word,Z,w,y,τ⟩,p⟩,ρ,W⟩ := x
  have ho : OpenOK P k (view Z) w a y τ p (ρ,showCut W) := hx.2
  have hu := ho.valid
  obtain ⟨E,M,hh,hb⟩ := hu
  refine ⟨hx.1,⟨E,M,?_,hb⟩,?_,ho.allowed,ho.hard⟩
  · exact ⟨hh.face.trans (marker_aligned W.1) (lex_order _ _) (represented _),
      hh.live,fun i j hij => hh.flat i j ((lex_order W.2.1 (marker (visible W.1))).same.mp hij).1,
      hh.near,hh.exact,hh.checks⟩
  · exact fun i j hij => ho.refines i j ((lex_order W.2.1 (marker (visible W.1))).same.mp hij).1

def polishNewCode : Build K (fun x : Skin.Split.New K n r l => polishNew x)
    (polishTime n t u'+200) := by
  apply Build.limit
  · apply Build.share (f:=fun x : Skin.Split.New K n r l => polish (x.2.2.1,x.2.2.2.1))
      (g:=fun x y => (strip x y.1,y.2))
    · exact (Build.pair (atom .snd).proj₂.proj₁ (atom .snd).proj₂.proj₂.proj₁).seq
        (polishCode Q U)
    · unfold strip; chrom
  · omega

def tableOf (x : Skin.Split.New K n r l) := Flag.place (showNew x)

def panelCode : Build K (fun z : Sheet K n r l × Draws n m =>
    (z.1.1,((tableOf z.1.1,z.1.2),z.2))) 500 := by
  apply Build.limit
  · unfold tableOf Flag.place showNew showRound showCut; dsimp only; chrom
  · decide

def plotTime (n m J t u D : ℕ) :=
  polishTime n t u + price n m J D (128*J) + 1000
def plotCode (R : Room n m (r+r) k J l) (D : ℕ) : Build K
    (fun z : PlotIn K n r l m => ((polishNew z.1).1,
      forecast K R D (128*J) (k+1) (by omega)
        ((tableOf (polishNew z.1).1,(polishNew z.1).2),z.2)))
    (plotTime n m J t u' D) := by
  apply Build.limit
  · exact (((Build.pair ((atom .fst).seq (polishNewCode Q U)) (atom .snd)).seq panelCode).seq
      (Build.pair (atom .fst) ((atom .snd).seq (compiled R D (128*J) (k+1) (by omega)))))
  · unfold plotTime; omega

theorem plot_ok (hg : sizeOK P n (128*J) D g) (a : Colors n) (x : Skin.Split.New K n r l)
    (hx : Skin.Split.prepared P k a x) :
    (randomize (plotCode Q U R D)).Gives l x (128*J) (plotTime n m J t u' D)
      (fun y => y.1.1 = x.1 ∧ Skin.Split.decided P k (128*J) g a y) := by
  have hc := fresh hx
  obtain ⟨⟨⟨word,Z,w,y,τ⟩,p⟩,ρ,W⟩ := x
  have ho : OpenOK P k (view Z) w a y τ p (ρ,showCut W) := hx.2
  have hm := ho.valid
  obtain ⟨E,M,hh,_⟩ := hm
  have hs := tight hh.live Q hh.face.aligned
  let V := (W.1,lex W.2.1 (marker (visible W.1)),W.2.2)
  have hf : OpenOK P k (view Z) w a y τ p (ρ,showCut V) := hc.2
  have hu := hf.ready hc.1.2.1 hg
  apply random
  apply (forecast_ok K R (b:=k+1) (z:=W.2.2.1) (D:=D) (j:=128*J)
    (τ:=τ) (ρ:=ρ) (F:=amp P.span) (H:=potential p) (g:=g) (w:=w) hs (by omega)).map
  exact fun _ h => ⟨rfl,hc,h hu⟩

end WLMI.Survey
end

/-! # All auxiliary algorithms of a recursion level without the dense matrix -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Survey
open Function Finset LV
variable {α β : Type} [Fintype α] [Fintype β] {m n b u J l a d k s : ℕ}
open WLMI.Flag
variable {p v : Price n} {C : Finset ℝ} {q : Mask n} {w : Wt n} {r : ℕ}
open Matrix Gauss Skin
variable {K : Type} [Field K] {A : Pack K n r} {a : Colors n} {t u' : ℕ}
  {i j : Fin n} {e : Color (Fin n)}

open Model Model.Build
variable [DecidableEq K] (Q : Copanel.Select K n r t) (U : Skin.Kit K n r u')

variable (R : Room n m (r+r) k J l) {P : Policy} {ρ τ : ℝ} {g D N h : ℕ}
open Skin.Split

def budget (P : Policy) (n m r N h j J l t u D : ℕ) :=
  10000*(n+1)+100*(P.error+P.margin)+Far.priceFee n+
  frontTime n m J t u+plotTime n m J t u D+Recover.cost n r h j l u+
  (bits N l).cost+(bits (size n) m).cost
def risk (n N J : ℕ) := 1+128*J + Three.risk n N

def equipment {j : ℕ} (G : Three.Gear n N h j)
    (R : Room n m (r+r) k J l) (hk : k ≤ n) (hg : sizeOK P n (128*J) D g)
    (hl : n+n < 2^l) :
    Tools K n r l P k (128*J) g (budget P n m r N h j J l t u' D)
      (risk n N J) := by
  refine ⟨randomize (initialCode Q U R hk),randomize (plotCode Q U R D),
    Recover.sew U G,?_,?_,?_,?_,?_,?_⟩
  · intro X; exact (Far.combine Q.pos).limit (by unfold budget; omega)
  · intro a x hx
    exact (init_ok Q U R hk a x hx).loosen (by unfold budget; omega) (by unfold risk; omega)
  · intro a x hx
    exact (plot_ok Q U R hg a x hx).loosen (by unfold budget; omega) (by unfold risk; omega)
  · intro s A w a h ρ τ z d hs ha hτ ht hd
    exact (Recover.sew_ok U G hl hs ha hτ ht hd).loosen
      (by unfold budget; omega) (by unfold risk; omega)
  · simp only [cost_randomize,Recover.tape]
    have hc : (bits (size n) m).cost = 1+m*((1+size n*(1+3))+3) := rfl
    unfold budget; omega
  · unfold budget; omega

end WLMI.Survey
end
