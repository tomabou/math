import WLMI.Delay.SpinePhase

/-! # Rectangular products for the two checkpoint sizes -/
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
variable {u b : ℕ}

structure Supply where
  A : MM.Family 20 12 12 35
  B : MM.Family 12 20 12 35
  C : MM.Family 20 20 12 41

open OAI.LinearAlgebra.MatrixExponent in
theorem supply : Nonempty Supply := by
  obtain ⟨p,i,hp,hi,⟨P⟩⟩ := MM.seed 20 12 12 35 (by norm_num [Rectangle.U,Rectangle.benchmark])
  obtain ⟨q,j,hq,hj,⟨Q⟩⟩ := MM.seed 12 20 12 35 (by norm_num [Rectangle.U,Rectangle.benchmark])
  obtain ⟨b,h,hb,hh,⟨B⟩⟩ := MM.seed 20 20 12 41 (by norm_num [Rectangle.U,Rectangle.benchmark])
  exact ⟨⟨⟨p,i,hp,hi,P⟩,⟨q,j,hq,hj,Q⟩,⟨b,h,hb,hh,B⟩⟩⟩

def side (n : ℕ) := MM.root (scale n)
theorem side_pos (n : ℕ) : 0 < side n := Nat.succ_pos _
theorem side_step (n : ℕ) : scale n ≤ side n ^ 2 := root_sq _
theorem side_upper (n : ℕ) : side n ^ 2 ≤ 4 * scale n := by
  have hs : 0 < Nat.sqrt (scale n) := Nat.sqrt_pos.mpr (scale_pos n)
  have he : side n ≤ 2 * Nat.sqrt (scale n) := by unfold side MM.root; omega
  exact (Nat.pow_le_pow_left he 2).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.sqrt_le _))

theorem side_lo (n : ℕ) : n ≤ side n ^ 20 :=
  (scale_lo _).trans ((Nat.pow_le_pow_left (side_step n) 10).trans_eq (pow_mul _ 2 10).symm)

theorem side_hi (hn : 0 < n) : side n ^ 20 ≤ 2^30*n := by
  calc
    _ = (side n ^ 2) ^ 10 := pow_mul _ 2 10
    _ ≤ (4*scale n)^10 := Nat.pow_le_pow_left (side_upper _) 10
    _ = 4^10*scale n^10 := mul_pow ..
    _ ≤ 4^10*(1024*n) := Nat.mul_le_mul_left _ (scale_hi hn)
    _ = _ := by ring

theorem side_top (n : ℕ) : outer n ≤ side n ^ 12 :=
  (Nat.pow_le_pow_left (side_step n) 6).trans_eq (pow_mul _ 2 6).symm

theorem side_bottom (n : ℕ) : side n ^ 6 ≤ 64*inner n := by
  rw [show 6=2*3 from rfl,pow_mul]
  exact (Nat.pow_le_pow_left (side_upper n) 3).trans_eq (mul_pow ..)

theorem side_med (n : ℕ) : side n ^ 12 ≤ 4096*outer n := by
  rw [show 12=2*6 from rfl,pow_mul]
  exact (Nat.pow_le_pow_left (side_upper n) 6).trans_eq (mul_pow ..)

def Near (n r : ℕ) := n^9 ≤ r^10
theorem Near.product (ha : Near n r) (hn : 0 < n) :
    (outer n+1)*(inner n+1) ≤ 2048*r := by
  have he : outer n*inner n ≤ 512*r := by
    apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Nat.zero_le _)
    unfold outer MM.inner
    rw [← pow_add,pow_right_comm]
    calc
      _ ≤ (1024*n)^9 := Nat.pow_le_pow_left (scale_hi hn) 9
      _ = 1024^9*n^9 := mul_pow ..
      _ ≤ 1024^9*r^10 := Nat.mul_le_mul_left _ ha
      _ = _ := by ring
  have ho := outer_pos n
  have hi := inner_pos n
  calc
    _ ≤ (2*outer n)*(2*inner n) := by gcongr <;> omega
    _ = 4*(outer n*inner n) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left 4 he).trans_eq (by ring)

theorem Near.root (ha : Near n r) (hn : 0 < n) : side n ^ 9 ≤ 16384*MM.root r := by
  apply sq_le_of_le_sq
  rw [pow_right_comm]
  have hh := ha.product hn
  have hg : scale n^9 ≤ 1024*r := by
    unfold outer MM.inner at hh; ring_nf at hh
    have he : scale n^9 ≤ 512*r := by
      apply le_of_pow_le_pow_left₀ (by decide : (10:ℕ) ≠ 0) (Nat.zero_le _)
      rw [pow_right_comm]
      exact (Nat.pow_le_pow_left (scale_hi hn) 9).trans (by
        rw [mul_pow,mul_pow]; exact Nat.mul_le_mul_left _ ha)
    omega
  calc
    _ ≤ (4*scale n)^9 := Nat.pow_le_pow_left (side_upper _) 9
    _ = 4^9*scale n^9 := mul_pow ..
    _ ≤ 4^9*(1024*MM.root r^2) :=
      Nat.mul_le_mul_left _ (hg.trans (Nat.mul_le_mul_left _ (root_sq _)))
    _ = _ := by ring

def Supply.factor (W : Supply) := 2^71 * (W.A.multiplier+W.B.multiplier+W.C.multiplier+1)
def Supply.mini (W : Supply) (n : ℕ) := W.factor*n*side n^15
def Supply.maxi (W : Supply) (n : ℕ) := W.factor*n*side n^21

variable (W : Supply) (hn : 0 < n)
include hn

theorem amount (ht : t ≤ W.A.multiplier+W.B.multiplier+W.C.multiplier+1)
    (hb : b ≤ 21) : t*(2*side n)^(20+b) ≤ W.factor*n*side n^b := by
  rw [mul_pow,pow_add (side n)]
  calc
    _ ≤ (W.A.multiplier+W.B.multiplier+W.C.multiplier+1) * (2^41*(2^30*n*side n^b)) := by
      gcongr
      · omega
      · exact side_hi hn
    _ = _ := by unfold Supply.factor; ring

theorem dimensions : n+n ≤ (2*side n)^20 ∧ outer n ≤ (2*side n)^12 := by
  have ha := side_lo n
  have hb := side_top n
  rw [mul_pow,mul_pow]
  norm_num
  omega

def middle : MM.Product K (outer n) (outer n) (inner n) (W.mini n) := by
  obtain ⟨_,h₂⟩ := dimensions hn
  have hm := h₂.trans (Nat.pow_le_pow_right (by have := side_pos n; omega)
    (by decide : 12 ≤ 20))
  apply (W.A.ofScale ⟨by decide,by decide,by decide⟩
    (by have := side_pos n; omega) hm h₂ ((inner_le n).trans h₂)).limit
  exact amount W hn (b:=15) (by omega) (by decide)

def smallA : MM.Product K n (outer n) (outer n) (W.mini n) := by
  obtain ⟨h₁,h₂⟩ := dimensions hn
  apply (W.A.ofScale ⟨by decide,by decide,by decide⟩ (by have := side_pos n; omega)
    ((Nat.le_add_right _ _).trans h₁) h₂ h₂).limit
  exact amount W hn (b:=15) (by omega) (by decide)

def smallB : MM.Product K (outer n) (n+n) (outer n) (W.mini n) := by
  obtain ⟨h₁,h₂⟩ := dimensions hn
  apply (W.B.ofScale ⟨by decide,by decide,by decide⟩ (by have := side_pos n; omega) h₂ h₁ h₂).limit
  exact amount W hn (b:=15) (by omega) (by decide)

def fullB : MM.Product K n (n+n) (outer n) (W.maxi n) := by
  obtain ⟨h₁,h₂⟩ := dimensions hn
  apply (W.C.ofScale ⟨by decide,by decide,by decide⟩ (by have := side_pos n; omega)
    ((Nat.le_add_right _ _).trans h₁) h₁ h₂).limit
  exact amount W hn (b:=21) (by omega) (by decide)

end WLMI.Spine
end

/-! # A concrete meter for the two kinds of rebuild -/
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
variable {u b : ℕ}

def Supply.check (W : Supply) (n : ℕ) :=
  saveBill n (n+n) (outer n) (inner n) (W.mini n) (W.mini n) (W.mini n)
def Supply.all (W : Supply) (n : ℕ) :=
  flushBill n (n+n) (outer n) (inner n) (W.mini n) (W.mini n) (W.maxi n)
def Supply.constant (W : Supply) := 10000000000+4*W.factor

def Supply.speed (W : Supply) (n r h l : ℕ) :=
  (W.constant*4096*16384)*n*MM.root r*(h+1)*(l+1)

variable (W : Supply) (hn : 0 < n) (hr : r ≤ n) (ha : Near n r)

include hn in
theorem Supply.check_le : W.check n ≤ W.constant*n*side n^15 := by
  have hq : outer n ≤ side n^15 :=
    (side_top n).trans (Nat.pow_le_pow_right (side_pos n) (by decide))
  have hb := (Delay.prep_le hn (Nat.le_add_right n n)).trans
    (Nat.mul_le_mul_left (3000000000*(n+n)) hq)
  unfold Supply.check saveBill Supply.constant Supply.mini
  ring_nf at hb ⊢; omega

include hn hr in
theorem Supply.all_le (h l : ℕ) :
    W.all n + buildFee n r h l ≤ W.constant*n*side n^21*(h+1)*(l+1) := by
  have hg := Nat.pow_le_pow_right (side_pos n) (by decide : 15 ≤ 21)
  have hb := ((side_lo n).trans (Nat.pow_le_pow_right (side_pos n) (by decide : 20 ≤ 21)))
  have hc := outer_hi hn
  have he : buildFee n r h l ≤ 100000000*n*side n^21*(h+1)*(l+1) := by
    unfold buildFee
    apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
    calc
      _ ≤ 30000*(2*n)*(1026*side n^21) := by gcongr <;> omega
      _ ≤ _ := by ring_nf; omega
  have hq : outer n ≤ side n^21 := by
    exact (side_top n).trans (Nat.pow_le_pow_right (side_pos n) (by decide))
  have hu := (Delay.prep_le hn (Nat.le_add_right n n)).trans
    (Nat.mul_le_mul_left (3000000000*(n+n)) hq)
  have hv : 100*(n+1)*(n+n+1) ≤ 600*n*side n^21 := by
    calc
      _ ≤ 100*(2*n)*(3*side n^21) := by gcongr <;> omega
      _ = _ := by ring
  have hm := Nat.mul_le_mul_left (W.factor*n) hg
  have hw : W.all n ≤ (9900000000+4*W.factor)*n*side n^21 := by
    unfold Supply.all flushBill Supply.mini Supply.maxi
    ring_nf at hu hv hm ⊢; omega
  apply le_trans (Nat.add_le_add
    ((hw.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos h))).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos l))) he)
  unfold Supply.constant; simp only [Nat.succ_eq_add_one]; ring_nf; omega

include hn ha in
theorem short (h l : ℕ) :
    W.check n ≤ inner n * W.speed n r h l := by
  calc
    W.check n ≤ W.constant*n*side n^15 := W.check_le hn
    _ = W.constant*n*(side n^6*side n^9) := by rw [← pow_add]
    _ ≤ W.constant*n*((4096*inner n)*(16384*MM.root r)) := by
      apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul ((side_bottom n).trans (by omega)) (ha.root hn)
    _ ≤ inner n * W.speed n r h l := by
      unfold Supply.speed; ring_nf; omega

include hn hr ha in
theorem long (h l : ℕ) :
    W.all n + buildFee n r h l ≤ outer n * W.speed n r h l := by
  calc
    _ ≤ W.constant*n*side n^21*(h+1)*(l+1) := W.all_le hn hr h l
    _ = W.constant*n*(side n^12*side n^9)*(h+1)*(l+1) := by rw [← pow_add]
    _ ≤ W.constant*n*((4096*outer n)*(16384*MM.root r))*(h+1)*(l+1) := by
      apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul (side_med n) (ha.root hn)
    _ = outer n * W.speed n r h l := by unfold Supply.speed; ring

def motor (W : Supply) (hn : 0 < n) (hr : r ≤ n) (ha : Near n r) (h l : ℕ) :
    Motor K n r h l :=
  ⟨W.check n,W.all n,W.speed n r h l,
    nextCode (middle W hn) (smallA W hn) (smallB W hn) (fullB W hn)
      (outer_pos n) (inner_pos n),short W hn ha h l,long W hn hr ha h l⟩

def coefficient (W : Supply) := 1000000000000+2*W.constant*4096*16384

include hn hr ha in
theorem pivot_le (h l : ℕ) :
    perPivot (motor (K:=K) W hn hr ha h l) ≤ coefficient W*n*MM.root r*(h+1)*(l+1) := by
  have h₁ := Delay.base_le hn
  have h₂ : 1 ≤ MM.root r := Nat.succ_pos _
  have h₃ := Nat.le_mul_of_pos_right n h₂
  have h₄ : light n r h l ≤ 11000000*n*MM.root r*(h+1)*(l+1) := by
    unfold light
    have := outer_hi hn
    apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right
    ring_nf; omega
  have hu := Nat.le_mul_of_pos_left h hn
  have hh := Nat.mul_le_mul_right h h₃
  change baseFee _ _ + _ + _ + _ + 2*W.speed n r h l ≤ _
  unfold coefficient Supply.speed headerFee
  ring_nf at h₄ hh ⊢; omega

end WLMI.Spine
end

/-! # Linking the factored price search to the blocking phase -/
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
variable {u b : ℕ}
abbrev LocalDesk (K : Type) (n : ℕ) := Rapid.Desk K n (n+n)
abbrev Data (K : Type) (n r : ℕ) := Wt (n+n) × Panel K n r × Card K n × Wt (n+n)

def store (u : Wt (n+n)) (P : Panel K n r) (y : LocalDesk K n) : Data K n r :=
  (u,P,card y.1,y.2)

structure Holds (P : Panel K n r) (y : LocalDesk K n) : Prop where
  kept : Honest y.1.1
  part : y.cfg.tab.2.1 = partition K n
  old : Spans P y.1.A.1.A
  live : Spans P y.1.A.1.out

def layout (i : Fin n) (x : Data K n r) := arrange i x.2.1 x.2.2.1.2.1.1.2
def header (x : Data K n r) : Portal.Header n :=
  let z := x.2.2.1.2
  (z.1.1,z.1.2.1,(z.1.2.2.1,z.1.2.2.2,z.2),x.2.2.2)
def ready (i : Fin n) (x : Data K n r) : Portal.Opening K n (width n r) :=
  (header x,factors (layout i x) x.2.2.1.1.1,x.1)

def layoutCode (i : Fin n) : Build K (fun x : Data K n r => layout i x) (50+placeTime n r) := by
  apply Build.limit
  · exact (Build.pair (atom .snd).proj₁ (atom .snd).proj₂.proj₁.proj₂.proj₁.proj₁.proj₂).seq
      (arrangeCode i)
  · omega

def readyTime (n r : ℕ) := 500+placeTime n r+partTime n r (outer n) (inner n)
def readyCode (i : Fin n) : Build K (fun x : Data K n r => ready i x) (readyTime n r) := by
  apply Build.limit
  · unfold ready header; dsimp only
    apply Build.pair
    · scalar
    · apply Build.pair
      · exact (Build.pair (layoutCode i) (atom .snd).proj₂.proj₁.proj₁.proj₁).seq factorsCode
      · scalar
  · unfold readyTime; omega

abbrev Blend (K : Type) (n r : ℕ) := Data K n r × Portal.Header n

def branchIn (i : Fin n) (x : Blend K n r) (w : Bits (n+n) l) : InitIn K n r l :=
  let z := x.2
  ((z.cost,dualR x.1.1 z.cost,w),
    (x.1.2.2.1.1,(z.labs,z.2.1,z.a,z.b),z.c),layout i x.1)

def branchFee (n r : ℕ) := 500+100*n+placeTime n r
def branchCode (i : Fin n) : Build K (fun z : Blend K n r × Bits (n+n) l =>
    branchIn i z.1 z.2) (branchFee n r) := by
  apply Build.limit
  · unfold branchIn Portal.Header.cost Portal.Header.labs Portal.Header.a Portal.Header.b Portal.Header.c
    dsimp only
    apply Build.pair
    · apply Build.pair
      · scalar
      · apply Build.pair
        · exact (Build.pair (atom .fst).proj₁.proj₁ (atom .fst).proj₂.proj₂.proj₂.proj₂).seq compCode
        · scalar
    · apply Build.pair
      · scalar
      · exact (atom .fst).proj₁.seq (layoutCode i)
  · unfold branchFee; omega

def outputCode : Build K (fun z : (Blend K n r × Bits (n+n) l) × Card K n =>
    (z.1.1.1.1,z.1.1.1.2.1,z.2,z.1.1.2.cost)) 100 := by
  apply Build.limit; unfold Portal.Header.cost; scalar; decide

variable {N : ℕ} {y : LocalDesk K n} {u : Wt (n+n)} {s : Finset (Fin (n+n))}
  (G : Three.Gear n N h k) (H : Fast.TreeCost K (Fin n) n a b)
  (J : Kit K n h) (M : Motor K n r h l)

def before (r l : ℕ) : Jet K (Data K n r) (Blend K n r) :=
  ((Portal.run G (width n r) l).input (readyCode ⟨0,J.pos⟩)).carry

def beforeTime (n r h l k : ℕ) :=
  readyTime n r+Portal.time n (width n r) h l k+3+2

theorem before_ok (hy : Holds P y) (ho : Ordered (front (view A)) (partition K n) u y.cfg)
    (hc : Common (front (view A)) (partition K n) s) (hf : s.card = n)
    (hd : 0 < defect y.cfg.tab) (hr : defect y.cfg.tab ≤ r) :
    (before G J r l).Gives l (store u P y) (Portal.error n N) (beforeTime n r h l k)
      (fun x => x.1 = store u P y ∧ x.2 = Portal.head (openPhase H u y.cfg)) := by
  have hg : Portal.Fits y.cfg.tab (factors (layout ⟨0,J.pos⟩ (store u P y)) y.1.A.1) :=
    ⟨hy.part,fun i _ h => (covers ho.closed.valid hy.part hr hy.old ⟨0,J.pos⟩ h).recover i⟩
  have hh := Portal.run_ok (l:=l) G H ho hg hc hf hd
  exact (Jet.Gives.input (x:=store u P y) (readyCode ⟨0,J.pos⟩) hh).carry

def after : Jet K (Blend K n r) (Data K n r) :=
  ⟨_,bits (n+n) l,.seq (.pair (.atom .copy)
    (.seq (branchCode ⟨0,J.pos⟩).program (phase J (top n (n+n)) M))) outputCode.program⟩

def afterTime (n r h l : ℕ) := branchFee n r+phaseFee n r h l+105

theorem interpose {X Y Z V : Type} {f : X → Y} {g : X × Z → V} {a b : ℕ}
    (B : Build K f a) (C : Cmd K Y Z) (E : Build K g b) (x : X)
    {z : Z} {u v : ℕ} (he : (C.run (f x)).1 = z) (ht : (C.run (f x)).2 + u ≤ v) :
    let d := Cmd.seq (.pair (.atom .copy) (.seq B.program C)) E.program
    (d.run x).1 = g (x,z) ∧ (d.run x).2 + u ≤ a+v+2+b := by
  simp only [Cmd.run,Atom.ticks,addCost,(B.spec x).1,he,(E.spec (x,z)).1]
  have := (B.spec x).2; have := (E.spec (x,z)).2
  exact ⟨trivial,by omega⟩

set_option maxRecDepth 4000 in
theorem after_ok (hy : Holds P y) (ho : Ordered (front (view A)) (partition K n) u y.cfg)
    (hw : Grid u) (hc : Common (front (view A)) (partition K n) s) (hf : s.card = n)
    (hd : 0 < defect y.cfg.tab) (hr : defect y.cfg.tab ≤ r) :
    ∃ v : LocalDesk K n, Holds P v ∧ cycle H u y.cfg = v.cfg ∧
    (after J M).Does l (store u P y,Portal.head (openPhase H u y.cfg)) (bad n)
      (fun x t => x = store u P v ∧ t + fund M v.1.A ≤
        afterTime n r h l + changes H u y.cfg*perPivot M + fund M y.1.A) := by
  let f := layout ⟨0,J.pos⟩ (store u P y)
  let d := Rapid.deskOpen H u y
  have hs := Rapid.opening H ho hw hc hf hd
  have hx : ∀ e, d.1.pair.2.2 (untag e).1 ≠ Option.some e →
      ∀ D : Tab K n (n+n), Spans f.1 D → Covers f D e :=
    fun _ he _ hh => covers ho.closed.valid hy.part hr hh ⟨0,J.pos⟩ he
  obtain ⟨z,hz,hb,hp,hv,he,hc'⟩ := phase_ok (F:=f) (z:=d.1) J M hy.kept hs hy.part hy.old hy.live hx
  refine ⟨(z,d.2),⟨hz,hb,hp,hv⟩,Prod.ext he rfl,?_⟩
  let X := (store u P y,Portal.head (openPhase H u y.cfg))
  apply Likely.map hc'
  intro w ht
  let t := phase J (top n (n+n)) M
  have heq : (t.run (branchIn ⟨0,J.pos⟩ X w)).1 = card z := ht.1
  have he' : (t.run (branchIn ⟨0,J.pos⟩ X w)).2 + fund M z.A ≤ phaseFee n r h l +
      changes H u y.cfg*perPivot M + fund M y.1.A := ht.2
  change ((after J M).run X w).1 = _ ∧ ((after J M).run X w).2 + fund M z.A ≤ _
  have hh := interpose (branchCode ⟨0,J.pos⟩) t outputCode (X,w) heq he'
  refine ⟨hh.1,hh.2.trans ?_⟩
  unfold afterTime; omega

end WLMI.Spine
end
