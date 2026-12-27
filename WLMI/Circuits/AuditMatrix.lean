import WLMI.NumberHeight.Collect
import WLMI.Circuits.DeckCopies

/-!
# Expressions that are correct for all numerical slot assignments

The checker is independent of all trial parameters, including the
input height. Its bounds come from the explicit settings.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open ColorHeight
open Weave Filter Function Finset
open scoped Classical

namespace Auditor
structure Run extends Site where
  seed : Fin N → toSite.K
  slots : Name → ℕ
abbrev Run.K (p : Run) := p.toSite.K
abbrev runs : Filter Run := ⊤
theorem all {P : Run → Prop} (h : ∀ᶠ p in runs, P p) : ∀ p, P p :=
  Filter.eventually_top.mp h
end Auditor

abbrev Ty.atRun (X : Ty) (p : Auditor.Run) := X.val p.K p.N
def Expr.atRun {X Y : Ty} (e : Expr X Y) (p : Auditor.Run) :
    X.atRun p → Y.atRun p := e.eval p.pos p.seed p.slots

namespace Auditor
structure Scope where
  A : Ty
  D : Run → Type
  val : ∀ p, D p → A.atRun p

variable {X Y Z : Ty}

def Gen (C : Scope) (Y : Ty) (f : ∀ p, C.D p → Y.atRun p) :=
  ∃ e : Expr C.A Y, Controlled e ∧ ∀ᶠ p in runs, ∀ x, e.atRun p (C.val p x) = f p x

abbrev NatG (C : Scope) (f : ∀ p, C.D p → ℕ) := Gen C .nat f
abbrev KG (C : Scope) (f : ∀ p, C.D p → p.K) := Gen C .field f
abbrev BitG (C : Scope) (f : ∀ p, C.D p → Bool) := Gen C .bit f
def Test (C : Scope) (f : ∀ p, C.D p → Prop) :=
  BitG C (fun p x => @decide (f p x) (Classical.propDecidable _))

def Scope.id (A : Ty) : Scope := ⟨A,A.atRun,fun _ x => x⟩

variable {C D : Scope} {f g : ∀ p, C.D p → Y.atRun p}

theorem Gen.here (C : Scope) : Gen C C.A C.val :=
  ⟨.atom .copy,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩

theorem Gen.congr (hf : Gen C Y f)
    (e : ∀ᶠ p in runs, ∀ x, f p x = g p x) : Gen C Y g := by
  obtain ⟨w,cw,h⟩ := hf
  refine ⟨w,cw,?_⟩
  filter_upwards [h,e] with p h e
  exact fun x => (h x).trans (e x)

theorem Gen.change (hf : Gen C Y f) (e : ∀ p x, f p x = g p x) : Gen C Y g :=
  hf.congr (Eventually.of_forall e)

theorem Gen.bind (hf : Gen C Y f) (a : Expr Y Z) (ca : Controlled a) :
    Gen C Z (fun p x => a.atRun p (f p x)) := by
  obtain ⟨b,cb,h⟩ := hf
  refine ⟨b.seq a,cb.seq ca,?_⟩
  filter_upwards [h] with p h
  intro x; rw [← h]; rfl

theorem Gen.pull (hf : Gen C Y f) (g : ∀ p, D.D p → C.D p)
    (hg : Gen D C.A (fun p x => C.val p (g p x))) :
    Gen D Y (fun p x => f p (g p x)) := by
  obtain ⟨a,ca,ha⟩ := hf
  exact (hg.bind a ca).congr (ha.mono fun _ h _ => h _)

end Auditor
end WLMI.Design
end

/-! # Closure under scalar operations and bounded conditions -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design.Auditor
open ColorHeight
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

section
variable {f : ∀ p, C.D p → X.atRun p} {g : ∀ p, C.D p → Y.atRun p}

theorem Gen.pair (hf : Gen C X f) (hg : Gen C Y g) :
    Gen C (X ⊗ₜ Y) (fun p i => (f p i,g p i)) := by
  obtain ⟨a,ca,ha⟩ := hf
  obtain ⟨b,cb,hb⟩ := hg
  refine ⟨.pair a b,ca.pair cb,?_⟩
  filter_upwards [ha,hb] with p ha hb
  intro i; rw [← ha,← hb]; rfl

theorem Gen.fst {u : ∀ p, C.D p → (Ty.pair X Y).atRun p} (h : Gen C (X ⊗ₜ Y) u) :
    Gen C X (fun p i => (u p i).1) := h.bind (.atom .fst) (.atom trivial)

theorem Gen.snd {u : ∀ p, C.D p → (Ty.pair X Y).atRun p} (h : Gen C (X ⊗ₜ Y) u) :
    Gen C Y (fun p i => (u p i).2) := h.bind (.atom .snd) (.atom trivial)

theorem Gen.cond {b : ∀ p, C.D p → Bool} {j : ∀ p, C.D p → X.atRun p}
    (hb : BitG C b) (hf : Gen C X f) (hj : Gen C X j) :
    Gen C X (fun p i => if b p i then f p i else j p i) := by
  obtain ⟨u,cu,hu⟩ := hb
  obtain ⟨a,ca,ha⟩ := hf
  obtain ⟨v,cv,hv⟩ := hj
  refine ⟨.ite u a v,cu.ite ca cv,?_⟩
  filter_upwards [hu,ha,hv] with p hu ha hv
  intro i; rw [← ha,← hv,← hu]; rfl

theorem Gen.ite {P : ∀ p, C.D p → Prop} [∀ p, DecidablePred (P p)]
    {j : ∀ p, C.D p → X.atRun p} (hp : Test C P) (hf : Gen C X f) (hj : Gen C X j) :
    Gen C X (fun p i => if P p i then f p i else j p i) :=
  (Gen.cond hp hf hj).change fun _ _ => by simp

end

theorem NatG.const (n : ℕ) : NatG C (fun _ _ => n) := by
  induction n with
  | zero => exact ⟨.atom .zero,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩
  | succ n ih =>
    have ho : NatG C (fun _ _ => 1) := ⟨.atom .one,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩
    exact (ih.pair ho).bind (.atom .add) (.atom trivial)

theorem NatG.size : NatG C (fun p _ => p.N) :=
  ⟨.size,.size,Eventually.of_forall fun _ _ => rfl⟩

theorem Gen.cell {a : ∀ p, C.D p → (.tab X : Ty).atRun p} {i : ∀ p, C.D p → ℕ}
    (ha : Gen C (.tab X) a) (hi : NatG C i) :
    Gen C X (fun p x => a p x (addr p.pos (i p x))) := by
  obtain ⟨a,ca,ha⟩ := ha
  obtain ⟨b,cb,hb⟩ := hi
  refine ⟨.read a b,ca.read cb,?_⟩
  filter_upwards [ha,hb] with p ha hb
  intro i; rw [← ha,← hb]; rfl

section
variable {f g : ∀ p, C.D p → ℕ}
theorem NatG.add (h : NatG C f) (k : NatG C g) :
    NatG C (fun p i => f p i + g p i) := (h.pair k).bind (.atom .add) (.atom trivial)
theorem NatG.mul (h : NatG C f) (k : NatG C g) :
    NatG C (fun p i => f p i * g p i) := (h.pair k).bind (.atom .mul) (.atom trivial)

theorem NatG.eq (h : NatG C f) (k : NatG C g) :
    Test C (fun p i => f p i = g p i) :=
  ((h.pair k).bind (.atom .eq) (.atom trivial)).change fun _ _ => by
    dsimp [Expr.atRun,Expr.eval,Op.eval]; congr

theorem NatG.le (h : NatG C f) (k : NatG C g) :
    Test C (fun p i => f p i ≤ g p i) :=
  ((h.pair k).bind (.atom .le) (.atom trivial)).change fun _ _ => by
    dsimp [Expr.atRun,Expr.eval,Op.eval]; congr
end

section
variable {f g : ∀ p, C.D p → p.K}
theorem KG.zero : KG C (fun _ _ => 0) := ⟨.atom .kzero,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩
theorem KG.one : KG C (fun _ _ => 1) := ⟨.atom .kone,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩
theorem KG.add (h : KG C f) (k : KG C g) :
    KG C (fun p i => f p i + g p i) := (h.pair k).bind (.atom .kadd) (.atom trivial)
theorem KG.sub (h : KG C f) (k : KG C g) :
    KG C (fun p i => f p i - g p i) := (h.pair k).bind (.atom .ksub) (.atom trivial)
theorem KG.mul (h : KG C f) (k : KG C g) :
    KG C (fun p i => f p i * g p i) := (h.pair k).bind (.atom .kmul) (.atom trivial)

theorem KG.test (h : KG C f) : Test C (fun p i => f p i = 0) :=
  (h.bind (.atom .test) (.atom trivial)).change fun _ _ => by
    dsimp [Expr.atRun,Expr.eval,Op.eval]; congr
end

end WLMI.Design.Auditor
end

/-! # Branches and the domains on which they have to be correct -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design.Auditor
open ColorHeight
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

variable {P Q : ∀ p, C.D p → Prop}
  {f : ∀ p, C.D p → X.atRun p}

abbrev Scope.sub (C : Scope) (P : ∀ p, C.D p → Prop) : Scope :=
  ⟨C.A,fun p => {x : C.D p // P p x},fun p x => C.val p x.val⟩

theorem Gen.sub (h : Gen C X f) (P : ∀ p, C.D p → Prop) :
    Gen (C.sub P) X (fun p x => f p x.val) :=
  h.pull (D:=C.sub P) (fun _ x => x.val) (Gen.here _)

theorem Test.congr (h : Test C P)
    (e : ∀ᶠ p in runs, ∀ x, P p x ↔ Q p x) : Test C Q := by
  apply Gen.congr h
  filter_upwards [e] with p he
  intro x
  rw [decide_eq_decide]; exact he x

theorem Test.change (h : Test C P) (e : ∀ p x, P p x ↔ Q p x) : Test C Q :=
  h.congr (Eventually.of_forall e)

theorem Test.dec {u : ∀ p, C.D p → Bool}
    (h : BitG C u) (e : ∀ p x, u p x = true ↔ P p x) : Test C P := by
  apply h.change
  intro p x
  rw [Bool.eq_iff_iff,decide_eq_true_iff]
  exact e _ _

theorem BitG.yes : BitG C (fun _ _ => true) := ⟨.atom .yes,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩
theorem BitG.no : BitG C (fun _ _ => false) := ⟨.atom .no,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩

theorem Test.not (h : Test C P) : Test C (fun p i => ¬ P p i) :=
  Test.dec (Gen.cond h BitG.no BitG.yes) fun _ _ => by simp

theorem Test.and (h : Test C P) (k : Test C Q) :
    Test C (fun p i => P p i ∧ Q p i) :=
  Test.dec (Gen.cond h k BitG.no) fun _ _ => by simp

theorem NatG.lt {a b : ∀ p, C.D p → ℕ} (h : NatG C a) (k : NatG C b) :
    Test C (fun p i => a p i < b p i) :=
  (k.le h).not.change fun _ _ => not_le

theorem Gen.split (h : Test C P)
    (l : Gen (C.sub P) X (fun p i => f p i.val))
    (r : Gen (C.sub (fun p i => ¬ P p i)) X (fun p i => f p i.val)) :
    Gen C X f := by
  obtain ⟨a,ca,ha⟩ := h
  obtain ⟨b,cb,hb⟩ := l
  obtain ⟨c,cc,hc⟩ := r
  refine ⟨.ite a b c,ca.ite cb cc,?_⟩
  filter_upwards [ha,hb,hc] with p ha hb hc
  intro i
  change (if (a.atRun p (C.val p i) : Bool) then b.atRun p (C.val p i) else c.atRun p (C.val p i)) = _
  simp only [ha,decide_eq_true_eq]
  split
  · exact hb ⟨i,‹_›⟩
  · exact hc ⟨i,‹_›⟩

theorem Test.split (h : Test C P)
    (l : Test (C.sub P) (fun p i => Q p i.val))
    (r : Test (C.sub (fun p i => ¬ P p i)) (fun p i => Q p i.val)) :
    Test C Q := Gen.split h l r

end WLMI.Design.Auditor
end

/-! # Variables local to a bounded loop -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design.Auditor
open ColorHeight
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

abbrev Scope.Aux (C : Scope) := ∀ p, C.D p → ℕ
abbrev Scope.Data (C : Scope) (Y : Ty) := ∀ p, C.D p → Y.atRun p
abbrev Scope.Trace (C : Scope) (Y : Ty) := ∀ p, C.D p → ℕ → Y.atRun p

abbrev Scope.each (C : Scope) (n : C.Aux) : Scope :=
  ⟨C.A ⊗ₜ .nat,fun p => Σ x, Fin (n p x),fun p x => (C.val p x.1,x.2.val)⟩

abbrev Scope.walk (C : Scope) (n : C.Aux) (Y : Ty) (f : C.Trace Y) : Scope :=
  ⟨C.A ⊗ₜ .nat ⊗ₜ Y,fun p => Σ x, Fin (n p x),fun p x =>
    (C.val p x.1,x.2.val,f p x.1 x.2.val)⟩

variable {n : C.Aux} {f : C.Trace Y}
  {g : C.Data X} {P : ∀ p, C.D p → Prop}

theorem Gen.each (h : Gen C X g) (n : C.Aux) :
    Gen (C.each n) X (fun p x => g p x.1) :=
  h.pull (D:=C.each n) (fun _ x => x.1) (Gen.here (C.each n)).fst

theorem NatG.index (n : C.Aux) : NatG (C.each n) (fun _ x => x.2.val) := (Gen.here (C.each n)).snd

theorem Gen.walk (h : Gen C X g) (n : C.Aux) (f : C.Trace Y) :
    Gen (C.walk n Y f) X (fun p x => g p x.1) :=
  h.pull (D:=C.walk n Y f) (fun _ x => x.1) (Gen.here (C.walk n Y f)).fst

theorem Gen.next {g : (C.each n).Data X} (h : Gen (C.each n) X g) (f : C.Trace Y) :
    Gen (C.walk n Y f) X g :=
  h.pull (D:=C.walk n Y f) (fun _ x => x) ((Gen.here (C.walk n Y f)).fst.pair (Gen.here (C.walk n Y f)).snd.fst)

theorem Gen.state (n : C.Aux) (f : C.Trace Y) :
    Gen (C.walk n Y f) Y (fun p x => f p x.1 x.2.val) := (Gen.here (C.walk n Y f)).snd.snd

def Fits (C : Scope) (n : C.Aux) := ∀ᶠ p in runs, ∀ x, n p x ≤ p.N

theorem Fits.each (h : Fits C n) (k : C.Aux) :
    Fits (C.each k) (fun p i => n p i.1) := h.mono fun _ h _ => h _

theorem Gen.table {a : C.Data (.tab X)}
    (h : Gen (C.each (fun p _ => p.N)) X (fun p x => a p x.1 x.2)) :
    Gen C (.tab X) a := by
  obtain ⟨q,cq,hq⟩ := h
  refine ⟨.table q,cq.table,?_⟩
  filter_upwards [hq] with p hq
  intro x; exact funext fun i => hq ⟨x,i⟩

end WLMI.Design.Auditor
end

/-! # Generating a recurrence on any prefix of the buffer -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design.Auditor
open ColorHeight
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

theorem _root_.WLMI.Design.Expr.bounded_atRun (a : Expr X .nat) (z : Expr X Y)
    (b : Expr (X ⊗ₜ .nat ⊗ₜ Y) Y) (p : Run) (x : X.atRun p) :
    (a.bounded z b).atRun p x =
    iterate (fun i y => if a.atRun p x ≤ i then y else b.atRun p (x,i,y)) (z.atRun p x) p.N := by
  change iterate (fun i y => if decide (a.atRun p x ≤ i) then y else b.atRun p (x,i,y))
      (z.atRun p x) p.N = _
  simp only [decide_eq_true_eq]

variable {n : C.Aux}


def Advances (n : C.Aux) (f : C.Trace Y) :=
  ∃ e : NumberHeight.Step C.A Y, Controlled e ∧ NumberHeight.Linear e ∧
    ∀ᶠ p in runs, ∀ i : (C.walk n Y f).D p,
      e.atRun p ((C.walk n Y f).val p i) = f p i.1 (i.2.val+1)

theorem Advances.gather (f : C.Trace Y)
    {o : Op (Y ⊗ₜ Y) Y} (ho : NumberHeight.Combiner o)
    {v : (C.each n).Data Y} (hv : Gen (C.each n) Y v)
    (he : ∀ p (i : (C.each n).D p),
      o.eval (K:=p.K) (N:=p.N) (f p i.1 i.2.val,v p i) = f p i.1 (i.2.val+1)) :
    Advances n f := by
  obtain ⟨a,ca,ha⟩ := hv
  refine ⟨NumberHeight.gather o a, NumberHeight.gather_control ho ca,
    NumberHeight.gather_linear ho ca.tame,?_⟩
  filter_upwards [ha] with p ha
  intro i
  change o.eval (K:=p.K) (N:=p.N) (f p i.1 i.2.val,
    a.atRun p ((C.each n).val p i)) = _
  rw [ha]
  exact he p i

theorem Gen.linear (f : C.Trace Y) (ha : NatG C n) (hfit : Fits C n)
    (hz : Gen C Y (fun p x => f p x 0))
    (hstep : Advances n f) :
    Gen C Y (fun p x => f p x (n p x)) := by
  obtain ⟨a,ca,ha⟩ := ha
  obtain ⟨z,cz,hz⟩ := hz
  obtain ⟨b,cb,eb,hb⟩ := hstep
  refine ⟨.bounded a z b,ca.bounded cz cb eb,?_⟩
  filter_upwards [ha,hz,hb,hfit] with p ha hz hb hfit
  intro x
  rw [Expr.bounded_atRun, ha, hz, iterate_min (n p x) p.N (f p x)
    (fun i y => b.atRun p (C.val p x,i,y)) (fun i hi => hb ⟨x,⟨i,hi⟩⟩),
    min_eq_right (hfit x)]

theorem NatG.sum {f : ∀ p, C.D p → ℕ → ℕ} (h : NatG C n) (s : Fits C n)
    (hf : NatG (C.each n) (fun p i => f p i.1 i.2.val)) :
    NatG C (fun p x => ∑ i ∈ range (n p x), f p x i) := by
  let a : C.Trace .nat := fun p x k => ∑ i ∈ range k, f p x i
  refine Gen.linear a h s (((NatG.const 0)).change fun _ _ => by simp [a]) ?_
  refine Advances.gather a .add hf ?_
  intro p i
  simp [Op.eval,a,sum_range_succ]

theorem NatG.sumFin {f : ∀ p x, Fin (n p x) → ℕ} (h : NatG C n) (s : Fits C n)
    (hf : NatG (C.each n) (fun p i => f p i.1 i.2)) :
    NatG C (fun p x => ∑ i, f p x i) := by
  let a := fun p x i => if e : i < n p x then f p x ⟨i,e⟩ else 0
  have ha : NatG (C.each n) (fun p i => a p i.1 i.2.val) :=
    hf.change fun p i => by simp only [a,dite_eq_left i.2.isLt]
  refine (NatG.sum (f:=a) h s ha).change fun p x => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [a,i.isLt]

theorem KG.sum {f : ∀ p, C.D p → ℕ → p.K} (h : NatG C n) (s : Fits C n)
    (hf : KG (C.each n) (fun p i => f p i.1 i.2.val)) :
    KG C (fun p x => ∑ i ∈ range (n p x), f p x i) := by
  let a : C.Trace .field := fun p x k => ∑ i ∈ range k, f p x i
  refine Gen.linear a h s ((KG.zero).change fun _ _ => by simp [a]) ?_
  refine Advances.gather a .kadd hf ?_
  intro p i
  simp [Op.eval,a,sum_range_succ]

theorem KG.sumFin {f : ∀ p x, Fin (n p x) → p.K} (h : NatG C n) (s : Fits C n)
    (hf : KG (C.each n) (fun p i => f p i.1 i.2)) :
    KG C (fun p x => ∑ i, f p x i) := by
  let a := fun p x i => if e : i < n p x then f p x ⟨i,e⟩ else 0
  have ha : KG (C.each n) (fun p i => a p i.1 i.2.val) :=
    hf.change fun p i => by simp only [a,dite_eq_left i.2.isLt]
  refine (KG.sum (f:=a) h s ha).change fun p x => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  simp [a,i.isLt]

theorem Test.allFin {P : ∀ p x, Fin (n p x) → Prop} (h : NatG C n) (s : Fits C n)
    (hp : Test (C.each n) (fun p i => P p i.1 i.2)) :
    Test C (fun p x => ∀ i, P p x i) := by
  have g := NatG.sumFin (f:=fun p x i => if P p x i then 0 else 1) h s
    (Gen.ite hp (NatG.const 0) (NatG.const 1))
  exact (NatG.eq g (NatG.const 0)).change fun p x => by
    simp [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]

theorem Gen.classicalIf {P : ∀ p, C.D p → Prop} {a b : C.Data X}
    (ht : Test C P) (ha : Gen C X a) (hb : Gen C X b) :
    Gen C X (fun p x => @_root_.ite _ (P p x) (Classical.propDecidable _) (a p x) (b p x)) :=
  (Gen.cond ht ha hb).change fun _ _ => by simp

end WLMI.Design.Auditor
end

/-! # Checking products of the small square matrices -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design.Auditor
open ColorHeight
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

variable {H L : C.Aux}

open Matrix

abbrev Scope.Mat (C : Scope) (H : C.Aux) := ∀ p x, Sq p.K (H p x)

abbrev both (C : Scope) (H : C.Aux) :=
  (C.each H).each (fun p w => H p w.1)

def Seen (C : Scope) (H : C.Aux) (A : C.Mat H) : Prop :=
  KG (both C H) (fun p x => A p x.1.1 x.1.2 x.2)

variable {A B : C.Mat H} {i j : ∀ p x, Fin (H p x)}

theorem Seen.get (a : Seen C H A) (hi : NatG C (fun p x => (i p x).val))
    (hj : NatG C (fun p x => (j p x).val)) :
    KG C (fun p x => A p x (i p x) (j p x)) :=
  Gen.pull a (D:=C) (fun p x => ⟨⟨x,i p x⟩,j p x⟩) (((Gen.here C).pair hi).pair hj)

theorem Seen.pull (a : Seen C H A) (g : ∀ p, D.D p → C.D p)
    (hg : Gen D C.A (fun p x => C.val p (g p x))) :
    Seen D (fun p x => H p (g p x)) (fun p x => A p (g p x)) :=
  Gen.pull a (D:=both D (fun p x => H p (g p x))) (fun p x => ⟨⟨g p x.1.1,x.1.2⟩,x.2⟩)
    (((Gen.each (Gen.each hg _) _).pair (Gen.each (NatG.index _) _)).pair (NatG.index _))

theorem Seen.each (a : Seen C H A) (n : C.Aux) :
    Seen (C.each n) (fun p x => H p x.1) (fun p x => A p x.1) :=
  a.pull (D:=C.each n) (fun _ x => x.1) (Gen.here (C.each n)).fst

theorem Seen.one (C : Scope) (H : C.Aux) : Seen C H (fun _ _ => 1) := by
  refine (Gen.ite (NatG.eq (Gen.each (NatG.index H) _) (NatG.index _)) KG.one KG.zero).change ?_
  intro p x
  simp [Matrix.one_apply,Fin.ext_iff]

theorem Seen.square {a : C.Data tableTy} (ha : Gen C tableTy a) (H : C.Aux) :
    Seen C H (fun p w => Design.square (H p w) p.pos (a p w)) := by
  have h := Gen.cell (ha.each H) (NatG.index H)
  exact Gen.cell (h.each _) (NatG.index _)

theorem Seen.mul (a : Seen C H A) (b : Seen C H B) (h : NatG C H) (s : Fits C H) :
    Seen C H (fun p w => A p w * B p w) := by
  let r : (C.each H).Aux := fun p w => H p w.1
  let k : (both C H).Aux := fun p w => H p w.1.1
  unfold Seen
  simp only [mul_apply]
  refine KG.sumFin (Gen.each (Gen.each h H) r) ((s.each H).each r) (KG.mul ?_ ?_)
  · exact (((a.each H).each r).each k).get (C:=(both C H).each k) (H:=fun p w => H p w.1.1.1) (i:=fun _ w => w.1.1.2) (j:=fun _ w => w.2)
      (Gen.each (Gen.each (NatG.index H) r) k) (NatG.index k)
  · exact (((b.each H).each r).each k).get (C:=(both C H).each k) (H:=fun p w => H p w.1.1.1) (i:=fun _ w => w.2) (j:=fun _ w => w.1.2)
      (NatG.index k) (Gen.each (NatG.index r) k)

theorem Seen.nz (a : Seen C H A) (h : NatG C H) (s : Fits C H) :
    NatG C (fun p x => Design.nz (A p x)) := by
  unfold Design.nz
  exact NatG.sumFin h s (NatG.sumFin (Gen.each h _) (s.each _)
    (Gen.classicalIf (KG.test a) (NatG.const 0) (NatG.const 1)))

end WLMI.Design.Auditor
end
