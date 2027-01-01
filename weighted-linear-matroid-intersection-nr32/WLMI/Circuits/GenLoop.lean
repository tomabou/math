import WLMI.NumberHeight.Collect
import WLMI.Circuits.Slots

/-!
# Families of small tables indexed by the height t
A single finite expression must work eventually, for every sufficiently
large allocation N, for every field and every distinct input alphabet.
-/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open ColorHeight
open Weave Filter Function Finset
open scoped Classical

structure Stage where
  t : ℕ
  N : ℕ
  pos : 0 < N
  letters : Sample ℚ t

abbrev Stage.K (p : Stage) := p.letters.w.El
abbrev Ty.atStage (X : Ty) (p : Stage) := X.val p.K p.N

def Stage.seed (p : Stage) : Fin p.N → p.K := fun i =>
  if h : i.val < p.t then p.letters.val ⟨i.val,h⟩ else 0

def Stage.large (p : Stage) (d : ℕ) := d ≤ p.t ∧ (2^p.t)^d ≤ p.N

theorem Stage.smaller {p : Stage} {c d : ℕ} (h : p.large d) (e : c ≤ d) :
    p.large c := ⟨e.trans h.1,(Nat.pow_le_pow_right (by positivity) e).trans h.2⟩

def stages : Filter Stage where
  sets := {s | ∃ d : ℕ, ∀ p : Stage, p.large d → p ∈ s}
  univ_sets := ⟨0,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨d,h⟩ e
    exact ⟨d,fun p hp => e (h p hp)⟩
  inter_sets := by
    rintro _ _ ⟨c,h⟩ ⟨d,g⟩
    exact ⟨max c d,fun p hp =>
      ⟨h p (Stage.smaller hp (le_max_left ..)),g p (Stage.smaller hp (le_max_right ..))⟩⟩

theorem at_stages {P : Stage → Prop} : (∀ᶠ p in stages, P p) ↔
    ∃ d : ℕ, ∀ p : Stage, p.large d → P p := Iff.rfl

theorem eventually_height {P : ℕ → Prop} (h : ∀ᶠ i in atTop, P i) :
    ∀ᶠ p in stages, P p.t := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact at_stages.mpr ⟨m,fun _ hp => hm _ hp.1⟩

theorem space {f : ℕ → ℕ} (h : Expo f) : ∀ᶠ p in stages, f p.t < p.N := by
  obtain ⟨d,g⟩ := h
  have hl : ∀ᶠ p in stages, p.large (d+1) := ⟨d+1,fun _ p => p⟩
  filter_upwards [hl,eventually_height g,eventually_height exp_top] with p a b h
  exact b.trans_lt ((Nat.pow_lt_pow_right h (Nat.lt_succ_self _)).trans_le a.2)

structure Scope where
  A : Ty
  D : Stage → Type
  val : ∀ p, D p → A.atStage p

variable {X Y Z : Ty}

def Expr.on (e : Expr X Y) (p : Stage) :
    X.atStage p → Y.atStage p := e.atHeight p.pos p.seed p.t

def Gen (C : Scope) (Y : Ty) (f : ∀ p, C.D p → Y.atStage p) :=
  ∃ e : Expr C.A Y, Controlled e ∧ ∀ᶠ p in stages, ∀ x, e.on p (C.val p x) = f p x

abbrev NatG (C : Scope) (f : ∀ p, C.D p → ℕ) := Gen C .nat f
abbrev RlG (C : Scope) (f : ∀ p, C.D p → ℝ) := Gen C .real f
abbrev KG (C : Scope) (f : ∀ p, C.D p → p.K) := Gen C .field f
abbrev BitG (C : Scope) (f : ∀ p, C.D p → Bool) := Gen C .bit f
def Test (C : Scope) (f : ∀ p, C.D p → Prop) :=
  BitG C (fun p x => @decide (f p x) (Classical.propDecidable _))

def Scope.id (A : Ty) : Scope := ⟨A,A.atStage,fun _ x => x⟩

variable {C D : Scope} {f g : ∀ p, C.D p → Y.atStage p}

theorem Gen.here (C : Scope) : Gen C C.A C.val :=
  ⟨.atom .copy,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩

theorem Gen.congr (hf : Gen C Y f)
    (e : ∀ᶠ p in stages, ∀ x, f p x = g p x) : Gen C Y g := by
  obtain ⟨w,cw,h⟩ := hf
  refine ⟨w,cw,?_⟩
  filter_upwards [h,e] with p h e
  exact fun x => (h x).trans (e x)

theorem Gen.change (hf : Gen C Y f) (e : ∀ p x, f p x = g p x) : Gen C Y g :=
  hf.congr (Eventually.of_forall e)

theorem Gen.bind (hf : Gen C Y f) (a : Expr Y Z) (ca : Controlled a) :
    Gen C Z (fun p x => a.on p (f p x)) := by
  obtain ⟨b,cb,h⟩ := hf
  refine ⟨b.seq a,cb.seq ca,?_⟩
  filter_upwards [h] with p h
  intro x; rw [← h]; rfl

theorem Gen.pull (hf : Gen C Y f) (g : ∀ p, D.D p → C.D p)
    (hg : Gen D C.A (fun p x => C.val p (g p x))) :
    Gen D Y (fun p x => f p (g p x)) := by
  obtain ⟨a,ca,ha⟩ := hf
  exact (hg.bind a ca).congr (ha.mono fun _ h _ => h _)

end WLMI.Design
end

/-! # Closure under scalar operations and bounded conditions -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open ColorHeight
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

section
variable {f : ∀ p, C.D p → X.atStage p} {g : ∀ p, C.D p → Y.atStage p}

theorem Gen.pair (hf : Gen C X f) (hg : Gen C Y g) :
    Gen C (X ⊗ₜ Y) (fun p i => (f p i,g p i)) := by
  obtain ⟨a,ca,ha⟩ := hf
  obtain ⟨b,cb,hb⟩ := hg
  refine ⟨.pair a b,ca.pair cb,?_⟩
  filter_upwards [ha,hb] with p ha hb
  intro i; rw [← ha,← hb]; rfl

theorem Gen.fst {u : ∀ p, C.D p → (Ty.pair X Y).atStage p} (h : Gen C (X ⊗ₜ Y) u) :
    Gen C X (fun p i => (u p i).1) := h.bind (.atom .fst) (.atom trivial)

theorem Gen.snd {u : ∀ p, C.D p → (Ty.pair X Y).atStage p} (h : Gen C (X ⊗ₜ Y) u) :
    Gen C Y (fun p i => (u p i).2) := h.bind (.atom .snd) (.atom trivial)

theorem Gen.cond {b : ∀ p, C.D p → Bool} {j : ∀ p, C.D p → X.atStage p}
    (hb : BitG C b) (hf : Gen C X f) (hj : Gen C X j) :
    Gen C X (fun p i => if b p i then f p i else j p i) := by
  obtain ⟨u,cu,hu⟩ := hb
  obtain ⟨a,ca,ha⟩ := hf
  obtain ⟨v,cv,hv⟩ := hj
  refine ⟨.ite u a v,cu.ite ca cv,?_⟩
  filter_upwards [hu,ha,hv] with p hu ha hv
  intro i; rw [← ha,← hv,← hu]; rfl

theorem Gen.ite {P : ∀ p, C.D p → Prop} [∀ p, DecidablePred (P p)]
    {j : ∀ p, C.D p → X.atStage p} (hp : Test C P) (hf : Gen C X f) (hj : Gen C X j) :
    Gen C X (fun p i => if P p i then f p i else j p i) :=
  (Gen.cond hp hf hj).change fun _ _ => by simp

end

theorem NatG.slot {a : ℕ → ℕ} (ha : Expo a) :
    NatG C (fun p _ => a p.t) := by
  refine ⟨.slot a,.slot a,?_⟩
  filter_upwards [space ha] with p h
  intro x
  exact min_eq_left (by omega : a p.t ≤ p.N-1)

theorem NatG.const (n : ℕ) : NatG C (fun _ _ => n) := slot (Expo.const n)
theorem NatG.height : NatG C (fun p _ => p.t) := slot Poly.nat.expo
theorem NatG.size : NatG C (fun p _ => p.N) :=
  ⟨.size,.size,Eventually.of_forall fun _ _ => rfl⟩

theorem Gen.alphabet : Gen C (.tab .field) (fun p _ => p.seed) :=
  ⟨.alphabet,.alphabet,Eventually.of_forall fun _ _ => rfl⟩

theorem Gen.cell {a : ∀ p, C.D p → (.tab X : Ty).atStage p} {i : ∀ p, C.D p → ℕ}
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
theorem NatG.sub (h : NatG C f) (k : NatG C g) :
    NatG C (fun p i => f p i - g p i) := (h.pair k).bind (.atom .sub) (.atom trivial)
theorem NatG.mul (h : NatG C f) (k : NatG C g) :
    NatG C (fun p i => f p i * g p i) := (h.pair k).bind (.atom .mul) (.atom trivial)
theorem NatG.mod (h : NatG C f) (k : NatG C g) :
    NatG C (fun p i => f p i % g p i) := (h.pair k).bind (.atom .mod) (.atom trivial)
theorem NatG.div (h : NatG C f) (k : NatG C g) :
    NatG C (fun p i => f p i / g p i) := (h.pair k).bind (.atom .div) (.atom trivial)

theorem NatG.eq (h : NatG C f) (k : NatG C g) :
    Test C (fun p i => f p i = g p i) :=
  ((h.pair k).bind (.atom .eq) (.atom trivial)).change fun _ _ => by
    dsimp [Expr.on,Expr.atHeight,Expr.eval,Op.eval]; congr

theorem NatG.le (h : NatG C f) (k : NatG C g) :
    Test C (fun p i => f p i ≤ g p i) :=
  ((h.pair k).bind (.atom .le) (.atom trivial)).change fun _ _ => by
    dsimp [Expr.on,Expr.atHeight,Expr.eval,Op.eval]; congr
end

section
variable {f g : ∀ p, C.D p → ℝ}
theorem RlG.zero : RlG C (fun _ _ => 0) := ⟨.atom .origin,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩
theorem RlG.one : RlG C (fun _ _ => 1) := ⟨.atom .unit,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩
theorem RlG.add (h : RlG C f) (k : RlG C g) :
    RlG C (fun p i => f p i + g p i) := (h.pair k).bind (.atom .plus) (.atom trivial)
theorem RlG.sub (h : RlG C f) (k : RlG C g) :
    RlG C (fun p i => f p i - g p i) := (h.pair k).bind (.atom .minus) (.atom trivial)
theorem RlG.le (h : RlG C f) (k : RlG C g) :
    Test C (fun p i => f p i ≤ g p i) :=
  ((h.pair k).bind (.atom .compare) (.atom trivial)).change fun _ _ => by
    dsimp [Expr.on,Expr.atHeight,Expr.eval,Op.eval]
end

section
variable {f g : ∀ p, C.D p → p.K}
theorem KG.zero : KG C (fun _ _ => 0) := ⟨.atom .kzero,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩
theorem KG.one : KG C (fun _ _ => 1) := ⟨.atom .kone,.atom trivial,Eventually.of_forall fun _ _ => rfl⟩
theorem KG.inv (h : KG C f) : KG C (fun p i => (f p i)⁻¹) := h.bind (.atom .kinv) (.atom trivial)
theorem KG.add (h : KG C f) (k : KG C g) :
    KG C (fun p i => f p i + g p i) := (h.pair k).bind (.atom .kadd) (.atom trivial)
theorem KG.sub (h : KG C f) (k : KG C g) :
    KG C (fun p i => f p i - g p i) := (h.pair k).bind (.atom .ksub) (.atom trivial)
theorem KG.mul (h : KG C f) (k : KG C g) :
    KG C (fun p i => f p i * g p i) := (h.pair k).bind (.atom .kmul) (.atom trivial)

end

end WLMI.Design
end

/-! # Branches and the domains on which they have to be correct -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open ColorHeight
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

variable {P Q : ∀ p, C.D p → Prop}
  {f : ∀ p, C.D p → X.atStage p}

abbrev Scope.sub (C : Scope) (P : ∀ p, C.D p → Prop) : Scope :=
  ⟨C.A,fun p => {x : C.D p // P p x},fun p x => C.val p x.val⟩

theorem Gen.sub (h : Gen C X f) (P : ∀ p, C.D p → Prop) :
    Gen (C.sub P) X (fun p x => f p x.val) :=
  h.pull (D:=C.sub P) (fun _ x => x.val) (Gen.here _)

theorem Test.congr (h : Test C P)
    (e : ∀ᶠ p in stages, ∀ x, P p x ↔ Q p x) : Test C Q := by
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

theorem Test.or (h : Test C P) (k : Test C Q) :
    Test C (fun p i => P p i ∨ Q p i) :=
  Test.dec (Gen.cond h BitG.yes k) fun p i => by by_cases u : P p i <;> simp [u]

theorem Test.imp (h : Test C P) (k : Test C Q) : Test C (fun p i => P p i → Q p i) :=
  (h.not.or k).change fun _ _ => by tauto

theorem Test.iff (h : Test C P) (k : Test C Q) : Test C (fun p i => P p i ↔ Q p i) :=
  ((h.imp k).and (k.imp h)).change fun _ _ => by tauto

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
  change (if (a.on p (C.val p i) : Bool) then b.on p (C.val p i) else c.on p (C.val p i)) = _
  simp only [ha,decide_eq_true_eq]
  split
  · exact hb ⟨i,‹_›⟩
  · exact hc ⟨i,‹_›⟩

end WLMI.Design
end

/-! # Variables local to a bounded loop -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open ColorHeight
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

abbrev Scope.Aux (C : Scope) := ∀ p, C.D p → ℕ
abbrev Scope.Data (C : Scope) (Y : Ty) := ∀ p, C.D p → Y.atStage p
abbrev Scope.Trace (C : Scope) (Y : Ty) := ∀ p, C.D p → ℕ → Y.atStage p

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

theorem Test.each (h : Test C P) (n : C.Aux) :
    Test (C.each n) (fun p x => P p x.1) := Gen.each h n

theorem NatG.index (n : C.Aux) : NatG (C.each n) (fun _ x => x.2.val) := (Gen.here (C.each n)).snd

theorem Gen.walk (h : Gen C X g) (n : C.Aux) (f : C.Trace Y) :
    Gen (C.walk n Y f) X (fun p x => g p x.1) :=
  h.pull (D:=C.walk n Y f) (fun _ x => x.1) (Gen.here (C.walk n Y f)).fst

theorem Gen.next {g : (C.each n).Data X} (h : Gen (C.each n) X g) (f : C.Trace Y) :
    Gen (C.walk n Y f) X g :=
  h.pull (D:=C.walk n Y f) (fun _ x => x) ((Gen.here (C.walk n Y f)).fst.pair (Gen.here (C.walk n Y f)).snd.fst)

theorem Gen.state (n : C.Aux) (f : C.Trace Y) :
    Gen (C.walk n Y f) Y (fun p x => f p x.1 x.2.val) := (Gen.here (C.walk n Y f)).snd.snd

def Fits (C : Scope) (n : C.Aux) := ∀ᶠ p in stages, ∀ x, n p x ≤ p.N

theorem Fits.bound {r : ℕ → ℕ} (hr : Expo r)
    (h : ∀ᶠ p in stages, ∀ x, n p x ≤ r p.t) : Fits C n := by
  filter_upwards [space hr,h] with p hr h
  exact fun x => (h x).trans hr.le

theorem Fits.cap {r : ℕ → ℕ} (hr : Expo r) : Fits C (fun p _ => r p.t) :=
  (space hr).mono fun _ h _ => h.le

theorem Fits.each (h : Fits C n) (k : C.Aux) :
    Fits (C.each k) (fun p i => n p i.1) := h.mono fun _ h _ => h _

theorem Gen.table {a : C.Data (.tab X)}
    (h : Gen (C.each (fun p _ => p.N)) X (fun p x => a p x.1 x.2)) :
    Gen C (.tab X) a := by
  obtain ⟨q,cq,hq⟩ := h
  refine ⟨.table q,cq.table,?_⟩
  filter_upwards [hq] with p hq
  intro x; exact funext fun i => hq ⟨x,i⟩

end WLMI.Design
end

/-! # Generating a recurrence on any prefix of the buffer -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Design
open ColorHeight
open Weave Filter Function Finset
open scoped Classical
variable {X Y Z : Ty} {C D : Scope}

theorem iterate_min {V : Type} (n m : ℕ) (f : ℕ → V) (g : ℕ → V → V)
    (e : ∀ i < n, g i (f i) = f (i+1)) :
    iterate (fun i y => if n ≤ i then y else g i y) (f 0) m = f (min m n) := by
  induction m with
  | zero => simp [iterate]
  | succ m ih =>
    rw [iterate,ih]
    by_cases h : n ≤ m
    · rw [ite_eq_left h,min_eq_right h,min_eq_right (h.trans (Nat.le_succ _))]
    · rw [ite_eq_right h,min_eq_left (le_of_not_ge h),min_eq_left (show m+1 ≤ n by omega)]
      exact e m (lt_of_not_ge h)

def Expr.bounded (a : Expr X .nat) (z : Expr X Y)
    (b : Expr (X ⊗ₜ .nat ⊗ₜ Y) Y) : Expr X Y :=
  .loop z (.ite (.seq (.pair (.seq (.atom .fst) a) (.seq (.atom .snd) (.atom .fst)))
    (.atom .le)) (.seq (.atom .snd) (.atom .snd)) b)

theorem Expr.bounded_on (a : Expr X .nat) (z : Expr X Y)
    (b : Expr (X ⊗ₜ .nat ⊗ₜ Y) Y) (p : Stage) (x : X.atStage p) :
    (a.bounded z b).on p x =
    iterate (fun i y => if a.on p x ≤ i then y else b.on p (x,i,y)) (z.on p x) p.N := by
  change iterate (fun i y => if decide (a.on p x ≤ i) then y else b.on p (x,i,y))
      (z.on p x) p.N = _
  simp only [decide_eq_true_eq]

variable {n : C.Aux}

theorem _root_.WLMI.ColorHeight.Certified.bounded {p : Expr X Y} {a : Expr X .nat} {q : Expr (X ⊗ₜ .nat ⊗ₜ Y) Y}
    (ha : Certified a) (hp : Certified p) (hq : Certified q) :
    Certified (a.bounded p q) := by
  apply hp.loop
  refine Certified.ite ?_ ?_ hq
  · exact Certified.seq (Certified.pair (Certified.seq (.atom trivial) ha)
      (Certified.seq (.atom trivial) (.atom trivial))) (.atom trivial)
  · exact Certified.seq (.atom trivial) (.atom trivial)


theorem _root_.WLMI.ColorHeight.Controlled.bounded
    {p : Expr X Y} {a : Expr X .nat} {q : NumberHeight.Step X Y}
    (ha : Controlled a) (hp : Controlled p) (hq : Controlled q)
    (e : NumberHeight.Linear q) : Controlled (a.bounded p q) := by
  refine hp.loop (Controlled.ite ?_ ?_ hq) (NumberHeight.Linear.ite _ .previous e)
  · exact Controlled.seq (Controlled.pair (Controlled.seq (.atom trivial) ha)
      (Controlled.seq (.atom trivial) (.atom trivial))) (.atom trivial)
  · exact Controlled.seq (.atom trivial) (.atom trivial)

def Advances (n : C.Aux) (f : C.Trace Y) :=
  ∃ e : NumberHeight.Step C.A Y, Controlled e ∧ NumberHeight.Linear e ∧
    ∀ᶠ p in stages, ∀ i : (C.walk n Y f).D p,
      e.on p ((C.walk n Y f).val p i) = f p i.1 (i.2.val+1)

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
    a.on p ((C.each n).val p i)) = _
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
  rw [Expr.bounded_on, ha, hz, iterate_min (n p x) p.N (f p x)
    (fun i y => b.on p (C.val p x,i,y)) (fun i hi => hb ⟨x,⟨i,hi⟩⟩),
    min_eq_right (hfit x)]

theorem Gen.loop (f : C.Trace .real) (ha : NatG C n) (hfit : Fits C n)
    (hz : Gen C .real (fun p x => f p x 0))
    (hstep : Gen (C.walk n .real f) .real (fun p i => f p i.1 (i.2.val+1))) :
    Gen C .real (fun p x => f p x (n p x)) := by
  obtain ⟨b,cb,hb⟩ := hstep
  exact Gen.linear f ha hfit hz ⟨b,cb,NumberHeight.Linear.real _,hb⟩

theorem Fits.succIndex (h : Fits C n) :
    Fits (C.each n) (fun _ i => i.2.val+1) :=
  h.mono fun _ h x => x.2.isLt.trans_le (h _)

theorem NatG.asReal (ha : NatG C n) (hfit : Fits C n) :
    RlG C (fun p x => n p x) := by
  apply Gen.loop (fun _ _ i => (i:ℝ)) ha hfit
  · simpa using (RlG.zero (C:=C))
  · simpa using (RlG.add (Gen.state n (Y:=.real) (fun _ _ i => (i:ℝ))) RlG.one)

end WLMI.Design
end
