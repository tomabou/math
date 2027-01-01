import WLMI.Uniformity.TwinPress

/-! # Supplying thin products for every level and for journal flushing -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Menu
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l b j M χ t r f f' g u a s H₀ : ℕ}
  {D : Tab K n (n+n)} {p q : Wt (n+n)}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {A : Base K n d} {J : Bands.Rack K n h}

def space (k h : ℕ) := 100*(h+2)*k^2
def stretch (h : ℕ) := 102*(h+2)
def pressFee (n d k χ : ℕ) := χ*((n+n)*(d+k))

structure Sizes (n d k h : ℕ) : Prop where
  power : ∃ g, k = 2^g
  short : k^2 ≤ n
  near : n+n ≤ 2^h
  dim : d = space k h

/-- Uniform in the field, with a specified product for each admissible shape. -/
structure Stock (l H χ : ℕ) where
  get : ∀ {m n w : ℕ}, 1 ≤ m → 1 ≤ n → 1 ≤ w → m ≤ 2^H → n ≤ 2^H →
    w^200 ≤ m^93 → w^2 ≤ n →
    Weave.CommonProduct l m n w (χ*(m*n)) × Weave.CommonProduct l m w n (χ*(m*n))

def Stock.ofFast (W : Weave.JointFast l H₀ t) : Stock l H₀ (H₀^t) where
  get a b c d e f g := (Classical.choice (W a b c d e f g).1,Classical.choice (W a b c d e f g).2)

structure Supply (n d k h l χ : ℕ) extends Sizes n d k h where
  wide : (2*k)^200 ≤ n^93
  logSize : ℕ
  rows : 8*n ≤ 2^logSize
  cols : d+k ≤ 2^logSize
  stock : Stock l logSize χ

namespace Sizes
variable (e : Sizes n d k h)
include e

theorem pos : 0 < k := by obtain ⟨g,hg⟩ := e.power; rw [hg]; positivity
theorem kn : k ≤ n := (Nat.le_self_pow (by decide : 2 ≠ 0) k).trans e.short
theorem hn : 0 < n := e.pos.trans_le e.kn
theorem hw : (2*k)^2 ≤ d := by
  rw [e.dim]; unfold space; ring_nf; omega
theorem len : d+k+1 ≤ stretch h*k^2 := by
  have := e.pos
  have := Nat.le_self_pow (by decide : 2 ≠ 0) k
  rw [e.dim]; unfold space stretch; ring_nf; omega

def supply (e : Sizes n d k h) (W : Stock l H₀ χ)
    (hw : (2*k)^200 ≤ n^93) (hn : 8*n ≤ 2^H₀) (hd : d+k ≤ 2^H₀) :
    Supply n d k h l χ := ⟨e,hw,H₀,hn,hd,W⟩
end Sizes

namespace Supply
variable (W : Supply n d k h l χ)
include W

theorem positive : 0 < d+k := Nat.add_pos_right _ W.pos
theorem panel {x : ℕ} (hx : x ≤ 2*k) : x^2 ≤ d+k :=
  (Nat.pow_le_pow_left hx _).trans (W.hw.trans (Nat.le_add_right ..))

def column (x : ℕ) (hx : n ≤ x) (he : x ≤ n+n) :
    Weave.CommonProduct l x (d+k) k (pressFee n d k χ) :=
  let P := (W.stock.get (W.hn.trans_le hx) W.positive W.pos (by have := W.rows; omega) W.cols
    (((Nat.pow_le_pow_left (show k ≤ 2*k by omega) _).trans W.wide).trans
      (Nat.pow_le_pow_left hx _)) (W.panel (by omega))).1
  P.limit (by unfold pressFee; gcongr)

def press (o : Twin.World) : Press o.El l n d k (pressFee n d k χ) :=
  ⟨(W.column n le_rfl (by omega)).get o,(W.column (n+n) (by omega) le_rfl).get o⟩

theorem press_ok : coherent% (W.press) := by
  intro a b R
  exact ⟨(W.column n le_rfl (by omega)).paired a b R,
    (W.column (n+n) (by omega) le_rfl).paired a b R,trivial⟩

variable (c : Choice n k f M j b)
def products (c : Choice n k f M j b) (i : ℕ) (hi : i < j) :
    Weave.CommonProduct l (2*(b*2^i)) (d+k) (2*2^i) (χ*((2*(b*2^i))*(d+k))) ×
    Weave.CommonProduct l (2*(b*2^i)) (2*2^i) (d+k) (χ*((2*(b*2^i))*(d+k))) := by
  have hx : 2*2^i ≤ 2^j := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by decide) hi
  have h : 2*(b*2^i) = b*(2*2^i) := by ring
  have hb := c.nonzero W.hn
  exact W.stock.get (by change 0 < 2*(b*2^i); positivity) W.positive (by change 0 < 2*2^i; positivity)
    (by rw [h]; exact (Nat.mul_le_mul_left b hx).trans (c.arm.trans W.rows)) W.cols
    (by rw [h]; exact c.thin W.pos W.wide hx) (W.panel (hx.trans c.width))

def tiles (c : Choice n k f M j b) (o : Twin.World) : Bands.Supplied o.El l d k b j χ := fun i hi =>
  ⟨Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (c.nonzero W.hn)),
    by have := c.nonzero W.hn; positivity,
    (W.products c i hi).1.get o,(W.products c i hi).2.get o⟩

theorem tiles_ok : coherent% (W.tiles c) := by
  intro a b R i hi
  exact ⟨(W.products c i hi).1.paired a b R,(W.products c i hi).2.paired a b R,trivial⟩

theorem chosen (hf : f ≤ k^2) :
    Choice n k f (width k f) (height k f) (batch n k f) := by
  obtain ⟨_,hg⟩ := W.power
  exact levels hg W.short hf

end Supply

def assemble (W : Supply n d k h l χ) (c : Choice n k f M j b)
    (P : Press K l n d k (pressFee n d k χ)) (t : Bands.Supplied K l d k b j χ) :
    Engine (@Bands.rack K _ n h _ W.hn W.hn W.near) d k l b j M χ (pressFee n d k χ) := by
  have hk := W.pos
  have hh := W.near
  have he := W.kn
  exact ⟨W.hn,hh,hk,by omega,by rw [c.split]; omega,
      Bands.assembleCode _ W.hn t 0 M _,
      Bands.assemble _ W.hn W.near (c.nonzero W.hn) t 0 M _,P⟩

mirror_code WLMI.Menu.assemble

theorem assembly_ok (W : Supply n d k h l χ) (c : Choice n k f M j b) :
    coherent% (fun o : Twin.World => assemble W c (W.press o) (W.tiles c o)) := by
  have a := W.press_ok
  have y := W.tiles_ok c
  together [a,y]

end WLMI.Menu
end

/-! # Reading the current deficit and selecting a compiled subroutine -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Menu
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l b j M χ t r f f' g u a s H₀ : ℕ}
  {D : Tab K n (n+n)} {p q : Wt (n+n)}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {A : Base K n d} {J : Bands.Rack K n h}

def holes (a : Lab n (n+n)) := #(univ.filter fun i => a i = none)
def holesCode : Build K (@holes n) (100*(n+1)) := by
  apply Build.limit
  · apply Build.equal (f:=fun a : Lab n (n+n) =>
      ∑ i, if a i = none then (1:ℕ) else 0)
    · apply sumNat; scalar
    · intro a; simp [holes]
  · norm_num; ring_nf; omega

def index (u : Launch K n d l) : Fin (n+1) :=
  ⟨holes u.2.2.1.1.1.1, Nat.lt_succ_of_le (by
    simpa [holes] using card_le_univ (univ.filter fun i => u.2.2.1.1.1.1 i = none))⟩

def indexCode : Build K (index (K:=K) (n:=n) (d:=d) (l:=l)) (200*(n+1)) := by
  apply Build.limit
  · let p : Build K (fun u : Launch K n d l => holes u.2.2.1.1.1.1) (20+100*(n+1)) :=
      (atom .snd).proj₂.proj₁.proj₁.proj₁.proj₁.seq holesCode |>.limit (by omega)
    apply (getD (p.seq (atom (.inside (n+1)))) (atom (.index (0 : Fin (n+1))))).equal
    intro u
    have hi : holes u.2.2.1.1.1.1 < n+1 := (index u).isLt
    simp [index,hi]
  · omega

theorem index_val (hs : Valid D (partition K n) F.1) (A : Base K n d) (α : Alphabet K l)
    (w : Bits (n+n) l) :
    (index (α,q,station p F A s,w)).val = defect F.1 :=
  count_free hs.ba

def fees (n h : ℕ) := 300*(n+1)+14*h
abbrev Call (K : Type) [Field K] [DecidableEq K] (n d l : ℕ) :=
  Cmd K (Launch K n d l) (Station K n d)

def selectCode (_ : Sizes n d k h) (c : Fin (n+1) → Call K n d l) : Call K n d l :=
  .seq (.pair (.atom .copy) indexCode.program)
    (Weave.dispatchCode (.seq (.atom .fst) (c 0)) c (Nat.clog 2 (n+1)) 0)

theorem select (e : Sizes n d k h) (c : Fin (n+1) → Call K n d l) :
    let p := selectCode e c
    ∀ x, (p.run x).1 = ((c (index x)).run x).1 ∧
      (p.run x).2 ≤ fees n h + ((c (index x)).run x).2 := by
  have hh : n+1 ≤ 2^h := by have := e.near; have := e.hn; omega
  dsimp only
  intro x
  obtain ⟨he,ht⟩ := Weave.dispatch_ok (.seq (.atom .fst) (c 0)) c (Nat.clog 2 (n+1)) 0 x (index x)
    (Nat.zero_le _) (by rw [zero_add]; exact (index x).isLt.trans_le (Nat.le_pow_clog (by decide) _))
  have hc : Nat.clog 2 (n+1) ≤ h := Nat.clog_le_of_le_pow hh
  have hi := indexCode.spec x
  simp only [selectCode,Cmd.run,Atom.ticks,addCost,hi.1]
  exact ⟨he,by have := hi.2; unfold fees; omega⟩

mirror_code WLMI.Menu.holesCode
mirror_code WLMI.Menu.indexCode
mirror_code WLMI.Menu.selectCode

end WLMI.Menu
end

/-! # Separating logarithmic costs, matrix widths and actual work -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Menu
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l b j M χ t r f f' g u a s H₀ : ℕ}
  {D : Tab K n (n+n)} {p q : Wt (n+n)}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {A : Base K n d} {J : Bands.Rack K n h}

open Flow
def rate (h l χ : ℕ) := 100000000*(h+4)^5*(l+1)*(χ+1)

theorem rate_one : 1000000*(h+4)^2 ≤ rate h l χ := by
  unfold rate; ring_nf; omega

theorem smallPay :
    query (Bands.pay d k h l M χ) ≤
      1000000*(h+4)^2*(l+1)*(χ+1)*(d+k+1)*(M+1) := by
  unfold query Bands.pay Ribbon.rangeFee Ribbon.eraseFee Bands.rowFee
  ring_nf; omega

theorem unit_le (hj : j ≤ h) :
    Epoch.price d k h l M χ j ≤ rate h l χ*(d+k+1)*(M+1) := by
  unfold Epoch.price Top.unit rate
  calc
    _ ≤ 1000000*(h+4)^2*(l+1)*(χ+1)*(d+k+1)*(M+1)*(100*(h+4)^3) := by
      have he : j+1 ≤ h+4 := by omega
      exact Nat.mul_le_mul smallPay (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))
    _ = _ := by ring

def weight (h l χ : ℕ) := rate h l χ * stretch h
theorem scale_le : rate h l χ ≤ weight h l χ :=
  Nat.le_mul_of_pos_right _ (by unfold stretch; omega)

theorem cost_limit (e : Sizes n d k h) (c : Choice n k f M j b) :
    Flow.limit (Chase.size n) j + 1 ≤ 5*(h+4)^2*n ∧ stages j+1 ≤ 8*k := by
  have hj := c.depth e.near e.kn
  have hw := c.width
  have hn : Chase.size n + 1 ≤ 4*n := by rw [Chase.size_eq]; have := e.hn; omega
  constructor
  · unfold Flow.limit
    have hu := Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.add_le_add_right hj 4) 2) hn
    have hl : 1 ≤ (h+4)^2*n := Nat.mul_pos (by positivity) e.hn
    rw [show 5*(h+4)^2*n=(h+4)^2*(4*n)+(h+4)^2*n by ring]
    exact Nat.add_le_add hu hl
  · unfold stages; have := e.pos; omega

set_option maxRecDepth 4000 in
theorem expense_le (e : Sizes n d k h) (c : Choice n k f M j b) :
    Top.expense (Chase.size n) 500 j ≤ weight h l χ * n * k := by
  let a := Flow.limit (Chase.size n) j
  obtain ⟨hl,hs⟩ := cost_limit e c
  let v := (h+4)^2*n
  have hv : 1 ≤ v := Nat.mul_pos (by positivity) e.hn
  have hk := e.pos
  have hx : stages j ≤ 8*(v*k) := by
    rw [← mul_assoc]; exact (show stages j ≤ 8*k by omega).trans
      (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_right _ hv))
  have hy : a ≤ 5*(v*k) := by
    rw [← mul_assoc]
    apply le_trans _ (Nat.le_mul_of_pos_right _ hk)
    unfold a v; rw [mul_assoc] at hl; omega
  have hz : (a+1)*(stages j+1) ≤ 40*(v*k) := by
    rw [show 40*(v*k)=5*(h+4)^2*n*(8*k) by unfold v; ring]
    exact Nat.mul_le_mul hl hs
  have ho : 1 ≤ v*k := Nat.mul_pos hv hk
  apply le_trans _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (rate_one.trans (scale_le (l:=l) (χ:=χ)))))
  change Top.expense _ _ _ ≤ 1000000*(h+4)^2*n*k
  rw [show 1000000*(h+4)^2*n*k=1000000*(v*k) by unfold v; ring]
  change (1000+5*500+100)*stages j+10+a*100+(1000+5*500+1000)*(a+1)*(stages j+1) ≤ _
  rw [mul_assoc (1000+5*500+1000)]
  omega

theorem danger_le (e : Sizes n d k h) (c : Choice n k f M j b) :
    bad n j ≤ 1000*(h+4)^2*n^4 := by
  obtain ⟨hl,hs⟩ := cost_limit e c
  have hk : stages j ≤ 8*n := by have := e.kn; omega
  have ht : steps n ≤ 7*n := by unfold steps Layer.limit; have := e.hn; omega
  unfold bad Epoch.risk Top.risk
  apply le_trans (Nat.mul_le_mul ht (Nat.mul_le_mul (Nat.mul_le_mul_right (n+n) hl) hk))
  ring_nf; omega

end WLMI.Menu
end

/-! # The two different charges in the priority search -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Menu
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l b j M χ t r f f' g u a s H₀ : ℕ}
  {D : Tab K n (n+n)} {p q : Wt (n+n)}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {A : Base K n d} {J : Bands.Rack K n h}

theorem rate_small : 6000*(h+1) ≤ weight h l χ := by
  exact le_trans (by ring_nf; omega) (rate_one.trans scale_le)

theorem priced (e : Sizes n d k h) (c : Choice n k f M j b) :
    Epoch.price d k h l M χ j ≤ 2*weight h l χ*k^2*M := by
  have hm : M+1 ≤ 2*M := by have := c.pos; omega
  apply (unit_le (c.depth e.near e.kn)).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left _ e.len) hm).trans
  unfold weight; exact le_of_eq (by ring)

set_option maxRecDepth 4000 in
theorem tokens (e : Sizes n d k h) (c : Choice n k f M j b) :
    steps n*perToken d k h l M χ j ≤ 35*weight h l χ*n*(k^2+2*k*f) := by
  let W := weight h l χ
  have hl : 6000*(h+1) ≤ W*k^2*M :=
    rate_small.trans ((Nat.le_mul_of_pos_right _ (pow_pos e.pos 2)).trans
      (Nat.le_mul_of_pos_right _ c.pos))
  have hu : 2 * Epoch.price d k h l M χ j ≤ 4*(W*k^2*M) :=
    (Nat.mul_le_mul_left 2 (priced e c)).trans_eq (by unfold W; ring)
  have ht : steps n ≤ 7*n := by unfold steps Layer.limit; have := e.hn; omega
  have hp : perToken d k h l M χ j ≤ 5*(W*k^2*M) :=
    (Nat.add_le_add hu hl).trans_eq (by ring)
  apply (Nat.mul_le_mul ht hp).trans
  calc
    _ = 35*W*n*k*(k*M) := by ring
    _ ≤ 35*W*n*k*(k+2*f) := Nat.mul_le_mul_left _ c.lower
    _ = _ := by unfold W; ring

theorem overhead (e : Sizes n d k h) :
    50000*(n+k+1)*(h+1) ≤ weight h l χ*n*k := by
  have hn := e.hn
  have hs : n+k+1 ≤ 3*n := by have := e.kn; omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hs)).trans
  apply le_trans _ (Nat.le_mul_of_pos_right _ e.pos)
  rw [show 50000*(3*n)*(h+1) = 150000*(h+1)*n by ring]
  exact Nat.mul_le_mul_right _ (le_trans (by ring_nf; omega) (rate_one.trans scale_le))

theorem search (e : Sizes n d k h) (c : Choice n k f M j b) :
    f*perSearch n d k h l b j M χ ≤ 18*weight h l χ*n*k^3 := by
  let W := weight h l χ
  have hs : f ≤ k^2 := c.upper.trans (by rw [sq]; gcongr; exact c.height)
  have h₁ : f*(50000*(n+k+1)*(h+1)+Flow.Top.expense (Chase.size n) 500 j) ≤
      2*(W*n*k^3) := by
    exact (Nat.mul_le_mul hs (Nat.add_le_add (overhead (l:=l) (χ:=χ) e)
      (expense_le (l:=l) (χ:=χ) e c))).trans_eq (by unfold W; ring)
  have h₂ : f*(Epoch.price d k h l M χ j*(b*2^j)) ≤ 16*(W*n*k^3) := by
    apply (Nat.mul_le_mul c.upper (Nat.mul_le_mul_right _ (priced e c))).trans
    calc
      _ = 2*W*k^3*(b*M^2*2^j) := by unfold W; ring
      _ ≤ 2*W*k^3*(8*n) := Nat.mul_le_mul_left _ c.full
      _ = _ := by ring
  unfold perSearch
  rw [mul_add]
  exact (Nat.add_le_add h₁ h₂).trans_eq (by unfold W; ring)

end WLMI.Menu
end

/-! # Merges and removals are paid for by pivot counts and column counts -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Menu
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l b j M χ t r f f' g u a s H₀ : ℕ}
  {D : Tab K n (n+n)} {p q : Wt (n+n)}
  {α : Weave.Good K l} {w : Bits (n+n) l} {F : Frame K n (n+n)}
  {A : Base K n d} {J : Bands.Rack K n h}

def extras (n d k h l χ : ℕ) :=
  100000*(n+1)+fees n h+baseCharge n d k h l (pressFee n d k χ)+
    (n+n)*removal d k h l+paid n d k h l (pressFee n d k χ)

def low (h l χ : ℕ) := 1000000*(h+1)*(l+1)*(χ+1)
theorem low_le : low h l χ ≤ rate h l χ := by
  unfold low rate; ring_nf; omega

set_option maxHeartbeats 800000 in
theorem extras_le (hk : 0 < k) (hn : k ≤ n) :
    extras n d k h l χ ≤ low h l χ*n*(d+k+1) := by
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  unfold extras low fees baseCharge Epoch.setup firstFee paid reload Ribbon.loadFee removal
    Ribbon.eraseFee rolling pressFee flushFee
  rw [Nat.succ_eq_add_one]
  ring_nf; omega

theorem base_le (e : Sizes n d k h) :
    extras n d k h l χ ≤ weight h l χ*n*k^2 := by
  apply (extras_le e.pos e.kn).trans
  apply (Nat.mul_le_mul (Nat.mul_le_mul_right n low_le) e.len).trans
  unfold weight; exact le_of_eq (by ring)

theorem pivot_le (e : Sizes n d k h) :
    per n d k ≤ 2*weight h l χ*n*k := by
  have h₁ : 4000*(n+1) ≤ weight h l χ*n*k := by
    have ha : 4000*(n+1) ≤ 8000*n := by have := e.hn; omega
    apply ha.trans
    apply le_trans _ (Nat.le_mul_of_pos_right _ e.pos)
    exact Nat.mul_le_mul_right _ (le_trans (by unfold low; ring_nf; omega) (low_le.trans scale_le))
  have h₂ : pushFee d k ≤ weight h l χ*n*k := by
    have hk : k+1 ≤ 2*k := by have := e.pos; omega
    have hn : d+k+1 ≤ stretch h*n := e.len.trans (Nat.mul_le_mul_left _ e.short)
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 5000 hk) hn).trans
    have hx : 10000 ≤ rate h l χ := le_trans (by unfold low; ring_nf; omega) low_le
    calc
      _ = 10000*stretch h*n*k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hx))
  exact (Nat.add_le_add h₁ h₂).trans_eq (by ring)

theorem flush_le (e : Sizes n d k h) (hf : k*f ≤ a) :
    f*paid n d k h l (pressFee n d k χ) ≤ weight h l χ*n*k*a := by
  have hu : paid n d k h l (pressFee n d k χ) ≤ weight h l χ*n*k^2 :=
    le_trans (Nat.le_add_left ..) (base_le e)
  apply (Nat.mul_le_mul_left f hu).trans
  rw [show f*(weight h l χ*n*k^2)=weight h l χ*n*k*(k*f) by ring]
  exact Nat.mul_le_mul_left _ hf

theorem first_search (e : Sizes n d k h) (c : Choice n k f M j b) :
    perSearch n d k h l b j M χ ≤ 18*weight h l χ*n*k^2 := by
  let W := weight h l χ
  have hu : b*M*2^j ≤ 8*n :=
    le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.le_self_pow (by decide : 2 ≠ 0) M))) c.full
  have hv : Epoch.price d k h l M χ j*(b*2^j) ≤ 16*(W*n*k^2) := by
    apply (Nat.mul_le_mul_right _ (priced e c)).trans
    calc
      _ = 2*W*k^2*(b*M*2^j) := by unfold W; ring
      _ ≤ 2*W*k^2*(8*n) := Nat.mul_le_mul_left _ hu
      _ = _ := by ring
  have hx : W*n*k ≤ W*n*k^2 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) k)
  exact (Nat.add_le_add (Nat.add_le_add ((overhead e).trans hx)
    ((expense_le e c).trans hx)) hv).trans_eq (by unfold W; ring)

def total (n k h l χ f a : ℕ) := 100*weight h l χ*n*(k^2+k*f+k*a)
theorem booked (e : Sizes n d k h) (c : Choice n k f M j b)
    (hf : k*s ≤ a) :
    100000*(n+1)+fees n h+Epoch.charge n d k h l b j M χ (pressFee n d k χ) f f' a s ≤
      total n k h l χ f a + (f-f')*perSearch n d k h l b j M χ := by
  have h₁ := base_le (l:=l) (χ:=χ) e
  have h₂ := Nat.mul_le_mul_left a (pivot_le (l:=l) (χ:=χ) e)
  have h₃ := tokens (l:=l) (χ:=χ) e c
  have h₄ := flush_le (l:=l) (χ:=χ) e hf
  have h₆ : perSearch n d k h l b j M χ ≤ 18*weight h l χ*n*k^2 := by
    exact first_search e c
  unfold Epoch.charge cycles total
  rw [add_mul (f-f'),one_mul]
  unfold extras at h₁
  ring_nf at h₁ h₂ h₃ h₄ h₆ ⊢; omega

end WLMI.Menu
end
