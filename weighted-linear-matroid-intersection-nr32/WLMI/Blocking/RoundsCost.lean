import WLMI.Blocking.MenuPhase

/-! # Coupling one price adjustment to the adaptive blocking routine -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Rounds
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l χ t r f f' g u a b s N j : ℕ}
  {D : Tab K n (n+n)} {p q w : Wt (n+n)}
  {α : Weave.Good K l} {R : Finset (Fin (n+n))}
  {A : Base K n d} {v v₀ : Config K n (n+n)}
  (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)
  (H : Fast.TreeCost K (Fin n) n a b)

abbrev Data (K : Type) (n d l : ℕ) := Alphabet K l × Wt (n+n) × Station K n d
abbrev Blend (K : Type) (n d l : ℕ) := Data K n d l × Portal.Header n
def store (α : Alphabet K l) (w : Wt (n+n)) (v : Config K n (n+n)) (A : Base K n d) (s : ℕ) :
    Data K n d l := (α,w,Portal.head v,A,s)

structure Ready (v : Config K n (n+n)) (A : Base K n d) (s : ℕ) : Prop where
  part : v.tab.2.1 = partition K n
  kept : Stored A v.tab
  space : Space A s

def openingCode : Build K (fun x : Data K n d l =>
    ((x.2.2.1,x.2.2.2.1.2,x.2.1) : Portal.Opening K n d)) 100 := by
  apply Build.limit; scalar; decide

def branch (x : Blend K n d l) (u : Bits (n+n) l) : Launch K n d l :=
  (x.1.1,dualR x.1.2.1 x.2.cost,(x.2,x.1.2.2.2),u)

def branchCode : Build K (fun x : Blend K n d l × Bits (n+n) l => branch x.1 x.2)
    (200*(n+1)) := by
  apply Build.limit
  · unfold branch Portal.Header.cost
    apply pair (atom .fst).proj₁.proj₁
    apply pair
    · exact (pair (atom .fst).proj₁.proj₂.proj₁ (atom .fst).proj₂.proj₂.proj₂.proj₂).seq compCode
    · scalar
  · omega

def outputCode : Build K (fun x : (Blend K n d l × Bits (n+n) l) × Station K n d =>
    ((x.1.1.1.1,x.1.1.1.2.1,x.2) : Data K n d l)) 100 := by
  apply Build.limit; scalar; decide

def before (d l : ℕ) : Jet K (Data K n d l) (Blend K n d l) :=
  ((Portal.run G d l).input openingCode).carry

def after : Jet K (Blend K n d l) (Data K n d l) :=
  ⟨_,bits (n+n) l,.seq (.pair (.atom .copy)
    (.seq branchCode.program (Menu.program (K:=K) W (top n (n+n))))) outputCode.program⟩

def process := (before G d l).link (after (K:=K) W)

def stop (u : Data K n d l) := decide (Menu.holes u.2.2.1.1.1 = 0)
def testTime (n : ℕ) := 200*(n+1)
def test : Build K (fun x : Data K n d l => stop x) (testTime n) := by
  apply Build.limit
  · exact nEq ((atom .snd).proj₂.proj₁.proj₁.proj₁.seq Menu.holesCode) (atom .nzero)
  · unfold testTime; omega

theorem stop_iff (ho : Ordered D (partition K n) w v) (α : Alphabet K l) (A : Base K n d) (s : ℕ) :
    stop (store α w v A s) = true ↔ defect v.tab = 0 := by
  change decide (#(univ.filter fun i => v.tab.1.2 i = none) = 0) = true ↔ _
  rw [decide_eq_true_eq,count_free ho.closed.valid.ba]; rfl

theorem before_ok (hr : Ready v A s) (ho : Ordered D (partition K n) w v)
    (hc : Common D (partition K n) R) (hf : R.card = n)
    (hd : 0 < defect v.tab) (α : Alphabet K l) :
    (before G d l).Gives l (store α w v A s) (Portal.error n N) (100+Portal.time n d h l j+3+2)
      (fun x => x.1 = store α w v A s ∧ x.2 = Portal.head (openPhase H w v)) := by
  have hh := Portal.run_ok (l:=l) G H ho (hr.kept.fits ho.closed.valid hr.part) hc hf hd
  exact (Jet.Gives.input (x:=store α w v A s) openingCode hh).carry

theorem opened (ho : Ordered D (partition K n) w v) (hw : Grid w)
    (hc : Common D (partition K n) R) (hf : R.card = n) (hd : 0 < defect v.tab) :
    let y := openPhase H w v
    Start D (partition K n) y.2 (dualR w y.2) (top n (n+n)) y.1 := by
  let y := openPhase H w v
  obtain ⟨μ,hg⟩ := adjust_ok H ho.closed.valid ho.feasible hw ho.gx ho.gy hc hf hd
  have h : Raised v.tab (weight v.2 (dualR w v.2)) v.X v.Y y.X y.Y μ := by
    rw [dualR_weight]; exact hg
  have h' := restart_ok ho.closed.valid ho.closed.good h
  rw [dualR_weight] at h'
  exact h'

end WLMI.Rounds
end

/-! # Priced transition between successive ordered configurations -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Rounds
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l χ t r f f' g u a b s N j : ℕ}
  {D : Tab K n (n+n)} {p q w : Wt (n+n)}
  {α : Weave.Good K l} {R : Finset (Fin (n+n))}
  {A : Base K n d} {v v₀ : Config K n (n+n)}
  (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)
  (H : Fast.TreeCost K (Fin n) n a b)

def trade (C f f' : ℕ) := (f-f')*(C/f)
def bill (n k h l χ f f' a : ℕ) :=
  Menu.total n k h l χ f a + trade (Menu.cap n k h l χ) f f'

theorem spare {x y : ℕ} (ht : x+100000*(n+1) ≤ 200*(n+1)+y+2+100) :
    x+10000*(n+1) ≤ y := by linarith

set_option maxRecDepth 4000 in
theorem after_ok (α : Weave.Good K l) (hr : Ready v A s) (ho : Ordered D (partition K n) w v)
    (hw : Grid w) (hc : Common D (partition K n) R) (hf : R.card = n) (hd : 0 < defect v.tab)
    (hz : defect v.tab ≤ k^2) (hs : s+2*changes H w v+(k+k) ≤ d) :
    ∃ A' s', Ready (cycle H w v) A' s' ∧ s' ≤ s+2*changes H w v+(k+k) ∧
      (after (K:=K) W).Does l (store α.val w v A s,Portal.head (openPhase H w v)) (Menu.danger n h)
        (fun x t => x = store α.val w (cycle H w v) A' s' ∧ t + 10000*(n+1) ≤
          bill n k h l χ (defect v.tab) (defect (cycle H w v).tab) (changes H w v)) := by
  have g := opened H ho hw hc hf hd
  obtain ⟨A',s',r,h₁,h₂,h₃,h₄,h₅,hg⟩ := Menu.program_ok W α g hr.part hr.kept hr.space hs hz
  refine ⟨A',s',⟨h₃,h₁,h₂⟩,h₄,?_⟩
  let X := (store α.val w v A s,Portal.head (openPhase H w v))
  let P := Menu.program (K:=K) W (top n (n+n))
  have htr : r ≤ Menu.cap n k h l χ / defect v.tab :=
    (Nat.le_div_iff_mul_le hd).mpr ((mul_comm _ _).trans_le h₅)
  apply Likely.map hg
  intro u hu
  have heq : (P.run (branch X u)).1 = (store α.val w (cycle H w v) A' s').2.2 := hu.1
  have ht : (P.run (branch X u)).2 + 100000*(n+1) ≤
      bill n k h l χ (defect v.tab) (defect (cycle H w v).tab) (changes H w v) := by
    rw [add_comm]
    exact hu.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ htr) _)
  change ((after (K:=K) W).run X u).1 = _ ∧ ((after (K:=K) W).run X u).2 + 10000*(n+1) ≤ _
  obtain ⟨he',ht'⟩ := Spine.interpose branchCode P outputCode (X,u) heq ht
  refine ⟨he',?_⟩
  exact spare ht'

def danger (n N h : ℕ) := Portal.error n N+Menu.danger n h

def gross (n d k h l j χ f f' a : ℕ) :=
  Portal.time n d h l j + bill n k h l χ f f' a

theorem turn_ok (α : Weave.Good K l) (hr : Ready v A s) (ho : Ordered D (partition K n) w v)
    (hw : Grid w) (hc : Common D (partition K n) R) (hf : R.card = n) (hd : 0 < defect v.tab)
    (hz : defect v.tab ≤ k^2) (hs : s+2*changes H w v+(k+k) ≤ d) :
    ∃ A' s', Ready (cycle H w v) A' s' ∧ s' ≤ s+2*changes H w v+(k+k) ∧
      (process (K:=K) W G).Does l (store α.val w v A s) (danger n N h)
        (fun x t => x = store α.val w (cycle H w v) A' s' ∧ t + (testTime n + 14) ≤
          gross n d k h l j χ (defect v.tab) (defect (cycle H w v).tab) (changes H w v)) := by
  obtain ⟨A',s',hr',hl,hg⟩ := after_ok W H α hr ho hw hc hf hd hz hs
  refine ⟨A',s',hr',hl,?_⟩
  apply Jet.Does.link (before_ok G H hr ho hc hf hd α.val)
  rintro ⟨_,_⟩ t ⟨⟨rfl,rfl⟩,ht⟩
  apply Jet.Does.weaken hg
  rintro x t' ⟨he,hc⟩
  exact ⟨he,by unfold testTime gross; omega⟩

end WLMI.Rounds
end

/-! # Two harmonic sums, one for work and one for partial batches -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Rounds
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l χ t r f f' g u a b s N j : ℕ}
  {D : Tab K n (n+n)} {p q w : Wt (n+n)}
  {α : Weave.Good K l} {R : Finset (Fin (n+n))}
  {A : Base K n d} {v v₀ : Config K n (n+n)}
  (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)
  (H : Fast.TreeCost K (Fin n) n a b)
variable {m C U : ℕ} {δ : ℝ}

def stats (C : ℕ) (w : Wt (n+n)) : ℕ → Config K n (n+n) → ℕ × ℕ
  | 0,_ => (0,0)
  | m+1,v =>
    if defect v.tab = 0 then (0,0) else
      let x := cycle H w v
      let y := stats C w m x
      (defect v.tab+y.1,trade C (defect v.tab) (defect x.tab)+y.2)

theorem trade_le (hc : f' < f) :
    (trade C f f' : ℝ) ≤ C * (harmonic f - harmonic f') := by
  have ht : ((C/f : ℕ):ℝ) * f ≤ C := by exact_mod_cast Nat.div_mul_le_self C f
  have hx := sub_nonneg.mpr (harmonic_mono hc.le)
  unfold trade
  rw [Nat.cast_mul,Nat.cast_sub hc.le]
  calc
    _ ≤ (f*(harmonic f-harmonic f'))*((C/f:ℕ):ℝ) :=
      mul_le_mul_of_nonneg_right (harmonic_lower hc.le) (by positivity)
    _ = ((C/f:ℕ):ℝ)*f*(harmonic f-harmonic f') := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ht hx

theorem stats_ledger (g : Budget D (partition K n) w q v₀ R U) (h₀ : At D (partition K n) w v₀ v δ)
    (hf : defect v.tab < m) (C : ℕ) :
    ∃ c, Ledger U (defect v.tab) δ (counts H w m v).1 c ∧
      ((stats H C w m v).1:ℝ) ≤ c ∧
      ((stats H C w m v).2:ℝ) ≤ C*harmonic (defect v.tab) := by
  induction m generalizing v δ with
  | zero => omega
  | succ m ih =>
    rw [counts,stats]
    by_cases he : defect v.tab = 0
    · simp only [he,ite_true,Nat.cast_zero]
      exact ⟨0,Ledger.stop _ _ (by simpa only [he] using h₀.bound g),le_rfl,
        mul_nonneg (by positivity) (harmonic_nonneg _)⟩
    simp only [ite_eq_right he]
    obtain ⟨μ,hj⟩ := cycle_ok H h₀.ordered g.integral g.common g.full (Nat.pos_of_ne_zero he)
    obtain ⟨c,hl,hc,hs⟩ := ih (h₀.next hj) (by have := hj.progress; omega)
    refine ⟨_,Ledger.step hj.progress hj.dist (h₀.debit g hj) hl,?_,?_⟩
    · rw [Nat.cast_add]
      exact add_le_add (le_mul_of_one_le_right (by positivity) hj.dist) hc
    · rw [Nat.cast_add]
      exact (add_le_add (trade_le hj.progress) hs).trans_eq (by ring)

theorem stats_bound (g : Budget D (partition K n) w q v R U) (hx : defect v.tab ≤ 2^h) (C : ℕ) :
    (stats H C w (n+1) v).1 ≤ U*(h+2) ∧ (stats H C w (n+1) v).2 ≤ C*(h+1) := by
  obtain ⟨c,g₁,g₂,g₃⟩ := stats_ledger H g g.beginAt (m:=n+1) (by unfold defect; omega) C
  have hg : Nat.clog 2 (defect v.tab) ≤ h := Nat.clog_le_of_le_pow hx
  have ha := g₂.trans (g₁.log_bound le_rfl)
  have hb := g₃.trans (mul_le_mul_of_nonneg_left (harmonic_log _) (by positivity))
  have he : (stats H C w (n+1) v).1 ≤ U*(Nat.clog 2 (defect v.tab)+2) := by exact_mod_cast ha
  have hf : (stats H C w (n+1) v).2 ≤ C*(Nat.clog 2 (defect v.tab)+1) := by exact_mod_cast hb
  exact ⟨he.trans (by gcongr),hf.trans (by gcongr)⟩

end WLMI.Rounds
end

/-! # A single stopped iteration, with an independent physical iteration bound -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Rounds
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l χ t r f f' g u a b s N j : ℕ}
  {D : Tab K n (n+n)} {p q w : Wt (n+n)}
  {α : Weave.Good K l} {R : Finset (Fin (n+n))}
  {A : Base K n d} {v v₀ : Config K n (n+n)}
  (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)
  (H : Fast.TreeCost K (Fin n) n a b)
variable {m C U : ℕ} {δ : ℝ}

def equity (n d k h l j χ : ℕ) (z y : ℕ × ℕ) :=
  z.1 * Portal.time n d h l j +
    100*Menu.weight h l χ*n*(k^2*z.1 + k*y.1 + k*z.2) + y.2

theorem budget_step {z y : ℕ × ℕ} :
    equity n d k h l j χ (z.1+1,a+z.2) (f+y.1,trade (Menu.cap n k h l χ) f f'+y.2) =
    gross n d k h l j χ f f' a + equity n d k h l j χ z y := by
  unfold equity gross bill Menu.total
  dsimp only
  ring

def iterate (m : ℕ) : Jet K (Data K n d l) (Data K n d l) :=
  Jet.iterate test (process (K:=K) W G) m

def needed (k : ℕ) (s : ℕ) (z : ℕ × ℕ) := s+2*z.2+(k+k)*z.1

set_option maxHeartbeats 800000 in
theorem repeat_ok (α : Weave.Good K l) (hr : Ready v A s) (ho : Ordered D (partition K n) w v)
    (hw : Grid w) (hc : Common D (partition K n) R) (hf : R.card = n)
    (hz : defect v.tab ≤ k^2) (hu : defect v.tab < u)
    (hm : (counts H w u v).1 < m) (hs : needed k s (counts H w u v) ≤ d) :
    ∃ V A' s', loop (Layer.step H w) u v = Option.some V ∧
      (iterate (K:=K) W G m).Gives l (store α.val w v A s) (m*danger n N h)
        (equity n d k h l j χ (counts H w u v) (stats H (Menu.cap n k h l χ) w u v) +
          (testTime n+14))
        (fun x => x = store α.val w V A' s') := by
  induction u generalizing m v s A with
  | zero => omega
  | succ u ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [loop,Layer.step,counts,stats]
      by_cases he : defect v.tab = 0
      · simp only [he,ite_true]
        refine ⟨v,A,s,rfl,Jet.stop test _ ((stop_iff ho _ _ _).mpr he) rfl ?_⟩
        exact le_trans (by omega : testTime n+10 ≤ testTime n+14) (Nat.le_add_left ..)
      simp only [ite_eq_right he]
      rw [counts] at hm hs
      simp only [ite_eq_right he,needed] at hm hs
      rw [mul_add,mul_add (k+k),mul_one] at hs
      have hn := Nat.pos_of_ne_zero he
      have hd : s+2*changes H w v+(k+k) ≤ d := by omega
      obtain ⟨A',s',hr',hs',ht⟩ := turn_ok W G H α hr ho hw hc hf hn hz hd
      obtain ⟨_,hg⟩ := Layer.cycle_ok H ho hw hc hf hn
      have hx := hg.progress
      obtain ⟨V,A'',s'',hv,hh⟩ := ih (m:=m) hr' hg.done (by omega) (by omega)
        (by omega) (by unfold needed; omega)
      refine ⟨V,A'',s'',hv,?_⟩
      rw [Nat.succ_mul,add_comm (m*_),budget_step]
      apply Jet.more test _ (mt (stop_iff ho _ _ _).mp he) ht hh
      omega

theorem tape (m : ℕ) :
    (iterate (K:=K) W G m).cost =
      1+m*((bits N l).cost+(bits N l).cost+1+(bits (n+n) l).cost+1+3) := by
  rw [iterate,Jet.cost_iterate]; rfl

end WLMI.Rounds
end

/-! # Width and step budgets for one digit, on the paired instance -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Rounds
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l χ t r f f' g u a b s N j : ℕ}
  {D : Tab K n (n+n)} {p q w : Wt (n+n)}
  {α : Weave.Good K l} {R : Finset (Fin (n+n))}
  {A : Base K n d} {v v₀ : Config K n (n+n)}
  (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)
  (H : Fast.TreeCost K (Fin n) n a b)
variable {m C U : ℕ} {δ : ℝ}

def moves (k : ℕ) := 20*k+1
def quota (k h : ℕ) := 11*k^2*(h+2)
def time (n d k h l j χ : ℕ) :=
  equity n d k h l j χ (20*k,quota k h) (quota k h,Menu.cap n k h l χ*(h+1)) +
    (testTime n+14)
def error (n k N h : ℕ) := moves k * danger n N h

theorem room (e : Menu.Sizes n d k h) {z : ℕ × ℕ}
    (hs : s ≤ 2*k^2) (h₁ : z.1 ≤ 20*k) (h₂ : z.2 ≤ quota k h) : needed k s z ≤ d := by
  rw [e.dim]
  apply (Nat.add_le_add (Nat.add_le_add hs (Nat.mul_le_mul_left 2 h₂))
    (Nat.mul_le_mul_left (k+k) h₁)).trans
  unfold quota Menu.space; ring_nf; omega

theorem limits (e : Menu.Sizes n d k h) (g : Budget D (partition K n) w q v R (11*r))
    (hp : 0 < r) (hr : r ≤ k^2) :
    passCount H w v ≤ 20*k ∧ pivotCount H w v ≤ quota k h := by
  obtain ⟨_,_,_,_,hs,hm⟩ := Layer.digit H g
  have hl : Nat.clog 2 (defect v.tab) ≤ h :=
    Nat.clog_le_of_le_pow ((Nat.sub_le _ _).trans (by have := e.near; omega))
  refine ⟨hs.trans ?_,hm.trans ?_⟩
  · have hh := MM.root_bound (r:=11*r) (by omega)
    nlinarith [sq_nonneg (MM.root (11*r))]
  · unfold quota; gcongr

theorem digit_ok (α : Weave.Good K l) (hv : Ready v A s)
    (g : Budget D (partition K n) w q v R (11*r))
    (hp : 0 < r) (hr : r ≤ k^2) (hz : defect v.tab ≤ r) (hs : s ≤ 2*r) :
    (iterate (K:=K) W G (moves k)).Gives l (store α.val w v A s) (error n k N h)
      (time n d k h l j χ) (fun x => x.2.2.1 = Portal.head (Layer.finish H w v)) := by
  have h₀ : defect v.tab ≤ 2^h := by unfold defect; have := W.near; omega
  obtain ⟨h₁,h₂⟩ := limits H W.toSizes g hp hr
  obtain ⟨h₃,h₄⟩ := stats_bound H g h₀ (Menu.cap n k h l χ)
  have h₅ := h₃.trans (Nat.mul_le_mul_right (h+2) (Nat.mul_le_mul_left 11 hr))
  have hd : needed k s (counts H w (n+1) v) ≤ d :=
    room W.toSizes (hs.trans (by gcongr)) h₁ h₂
  have hm : (counts H w (n+1) v).1 < moves k := Nat.lt_succ_of_le h₁
  obtain ⟨v',A',s',he,hg⟩ := repeat_ok W G H α hv g.initial g.integral g.common g.full
    (hz.trans hr) (by unfold defect; omega) hm hd
  apply hg.weaken _ _ le_rfl
  · rintro x rfl; rw [Layer.finish,he]; rfl
  · unfold time equity
    unfold passCount pivotCount at *
    dsimp only
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ h₁)
      (Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ h₁)
        (Nat.mul_le_mul_left _ h₅)) (Nat.mul_le_mul_left _ h₂)))) h₄) _

end WLMI.Rounds
end

/-! # One paired digit takes n times the cube of the buffer width, up to logs -/

noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Rounds
open Function Finset Layer WLMI.Ordering LV Model Model.Build Panel Epoch
open WLMI.Flag (partition Alphabet)
variable {K : Type} [Field K] [DecidableEq K] {n d k h l χ t r f f' g u a b s N j : ℕ}
  {D : Tab K n (n+n)} {p q w : Wt (n+n)}
  {α : Weave.Good K l} {R : Finset (Fin (n+n))}
  {A : Base K n d} {v v₀ : Config K n (n+n)}
  (W : Menu.Supply n d k h l χ) (G : Three.Gear n N h j)
  (H : Fast.TreeCost K (Fin n) n a b)
variable {m C U : ℕ} {δ : ℝ}

def factor (h l j χ : ℕ) :=
  240000000*Menu.stretch h*Half.logs h l j+
  10000*Menu.weight h l χ*(h+2)+500

theorem time_le (e : Menu.Sizes n d k h) :
    time n d k h l j χ ≤ factor h l j χ*n*k^3 := by
  have hn := e.hn
  have hk := e.pos
  have hd : d+1 ≤ Menu.stretch h*k^2 := by have := e.len; omega
  have hp : 20*k*Portal.time n d h l j ≤ 240000000*Menu.stretch h*Half.logs h l j*n*k^3 := by
    apply (Nat.mul_le_mul_left (20*k) Portal.time_le).trans
    have hn' : n+1 ≤ 2*n := by omega
    apply (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn') hd))).trans
    exact le_of_eq (by ring)
  have ht : testTime n+14 ≤ 500*n*k^3 :=
    le_trans (by unfold testTime; omega) (Nat.le_mul_of_pos_right _ (pow_pos hk 3))
  let W := Menu.weight h l χ
  have hh : 100*W*n*(k^2*(20*k)+k*quota k h+k*quota k h) +
      Menu.cap n k h l χ*(h+1) ≤ 10000*W*(h+2)*n*k^3 := by
    change 100*W*n*_ + 18*W*n*k^3*(h+1) ≤ _
    unfold quota; ring_nf; omega
  unfold time equity factor
  dsimp only
  rw [add_assoc (20*k*_)]
  apply (Nat.add_le_add (Nat.add_le_add hp hh) ht).trans
  exact le_of_eq (by unfold W; ring)

theorem steps_le (hk : 0 < k) : moves k ≤ 21*k := by unfold moves; omega

theorem tape_le (hn : 0 < n) (hk : 0 < k) (hg : N ≤ u*n) :
    (iterate (K:=K) W G (moves k)).cost ≤ 500*(l+1)*(u+1)*n*k := by
  rw [tape]
  apply le_trans (b:=1+21*k*((bits (u*n) l).cost+(bits (u*n) l).cost+1+
    (bits (n+n) l).cost+1+3))
  · have he := steps_le hk
    simp only [bits,Source.cost]
    gcongr
  · obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hn
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le hk
    rw [hi,ha]
    simp only [bits,Source.cost]
    ring_nf; omega

end WLMI.Rounds
end
