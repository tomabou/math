import NR53.CableView
import NR53.HeavySelect
import NR53.CableProgram

/-! The equal-price support at the bottom can be detected from the transported upper input. In particular an axis added later cannot be a spurious candidate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin
section
open Matrix Finset Module Skew Replace Replace.Adaptive Replace.Streak
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
variable {σ : Session F I} {o b k r : ℕ} {i j a : I} {z : Mem F}
namespace Steady
variable (g : Steady σ o b a)

include g

theorem atZero : Signal σ o a := g.signals 0 (Nat.zero_le _)

theorem firstGap (v : σ.uncut o i ≠ 0) :
    σ.charge o i - σ.target o = σ.gap o b i := by
  by_cases e : i = a
  · rw [e,g.atZero.price,g.firstPin,sub_self]
  have z := g.key_gap e (Nat.zero_le b) v
  rw [g.time.initial,sub_zero] at z
  exact z

theorem firstNorm (w : σ.gap o b i = 0) :
    read σ.axes (σ.upperInput o b) i / read σ.axes (σ.upperInput o b) a =
      σ.uncut o i / σ.uncut o a := by
  by_cases e : i = a
  · rw [e,div_self g.recover.live,div_self g.atZero.live]
  have h := g.recover.part (Nat.zero_le b) e
  have u : σ.timeAt o 0 ≤ σ.gap o b i ∧ σ.gap o b i < σ.timeAt o (0+1) := by
    rw [w,← g.time.initial]
    exact ⟨le_rfl,g.time.step _ (Nat.zero_le _)⟩
  rw [ite_eq_left u] at h
  rw [← h,Session.series,Nat.add_zero,g.atZero.ratio_at]
  by_cases n : σ.uncut o i = 0
  · simp [n]
  rw [g.firstGap n,w,ite_eq_left ⟨le_rfl,mul_pos (by decide) g.atZero.pos⟩]

theorem options (i : I) : usable (σ.gap o b) (read σ.axes (σ.upperInput o b)) i ↔
    σ.charge o i = σ.target o ∧ σ.uncut o i ≠ 0 := by
  constructor
  · rintro ⟨e,u⟩
    have n : σ.uncut o i ≠ 0 := by
      intro y
      exact div_ne_zero u g.recover.live ((g.firstNorm e).trans (by rw [y,zero_div]))
    exact ⟨sub_eq_zero.mp ((g.firstGap n).trans e),n⟩
  rintro ⟨v,n⟩
  have z := (g.firstGap n).symm.trans (sub_eq_zero.mpr v)
  refine ⟨z,fun y => div_ne_zero n g.atZero.live ((g.firstNorm z).symm.trans ?_)⟩
  rw [y,zero_div]

end Steady
end

/-! Selection in a compressed step preserves the exact tie-breaking order, including equal largest keys. -/
section
open Matrix Finset Replace
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]

theorem largest_agree {f g : ℕ → Bool} {v w : ℕ → ℤ} {n : ℕ}
    (e : ∀ i < n, f i = g i) (k : ∀ i < n, v i = w i) :
    largest f v n = largest g w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change prefer _ _ n (largest f v n) = prefer _ _ n (largest g w n)
    have h : largest g w n < n+1 := by
      have := largest_bound g w n
      omega
    rw [ih (fun i b => e i (by omega)) (fun i b => k i (by omega))]
    rw [prefer,prefer,e _ (Nat.lt_succ_self n),e _ h,k _ (Nat.lt_succ_self n),k _ h]

theorem same_pivot {n : ℕ} {r : Mem ℤ} {c d : Directive} {x y : Mem F}
    (e : I ≃ Fin n)
    (t : ∀ i, eligible c x (e i).val = true ↔ eligible d y (e i).val = true)
    (h : ∀ i, c.2.2.2.2 (e i).val = d.2.2.2.2 (e i).val) :
    Replace.vote n c r x = Replace.vote n d r y := by
  apply largest_agree
  · intro k v
    obtain ⟨i,u⟩ := e.surjective ⟨k,v⟩
    have p := t i
    rw [u] at p
    exact Bool.eq_iff_iff.mpr p
  intro k v
  obtain ⟨i,u⟩ := e.surjective ⟨k,v⟩
  have p := h i
  rw [u] at p
  unfold grade
  rw [show c.2.2.2.2 k = d.2.2.2.2 k from p]

end

/-! One compressed directive produces exactly the same pivot index and accumulated displacement as the entire sequential run. -/
section
open Matrix Finset Module Skew Replace Replace.Adaptive Replace.Streak
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
variable {σ : Session F I} {o b k r : ℕ} {i j a : I} {z : Mem F}

section

structure Bundled (σ : Session F I) (o b : ℕ) (c : Directive) (z : Mem F) : Prop where
  labels : Streak.Labels σ.axes c (σ.gap o b) (σ.timeAt o) b
  favor : ∀ i, c.2.2.2.2 (σ.axes i).val = (guides σ.arg o).2 (σ.axes i).val
  upper : Proportional (read σ.axes z) (read σ.axes (σ.upperInput o b))

variable {c : Directive}

namespace Steady
variable (g : Steady σ o b a) (f : Bundled σ o b c z)
include g f

theorem decision : Replace.vote σ.arg.1.2.1 c (σ.arg.1.2.2.2 o) z = (σ.axes a).val := by
  rw [← g.atZero.selected,σ.chooseAt g.atZero.valid]
  apply same_pivot σ.axes _ f.favor
  intro i
  rw [f.labels.eligible_iff,f.upper.ne i]
  exact (g.options i).trans (by simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',decide_eq_false_iff_not];rfl)

theorem bundle {m : Mem Directive} {B : Grid ℤ} (e : m k = c)
    (r₀ : B k = σ.arg.1.2.2.2 o) :
    ballot (σ.arg.1.2.1,m) B k z =
      ((σ.axes a).val,tab 0 σ.arg.1.2.1 (fun j =>
        unit F (σ.axes a).val j - ratio c z (σ.axes a).val j)) := by
  simp only [ballot,e,r₀,g.decision f]

theorem bundle_at {m : Mem Directive} {B : Grid ℤ} (e : m k = c)
    (r₀ : B k = σ.arg.1.2.2.2 o) (i : I) :
    (ballot (σ.arg.1.2.1,m) B k z).2 (σ.axes i).val =
      axis F i a - Streak.merge a (σ.series o a) (b+1) i := by
  rw [g.bundle f e r₀]
  simp only [tab_in _ _ (σ.axes i).isLt,unit_at,f.labels.column (f.upper.seen g.recover)]

end Steady

end

/-! Static data needed per run, and reads of the price and priority state at its entry. -/
section
variable {x : Delayed.Item} {u : Guides}

structure Timetable (σ : Session F I) (o b : ℕ) (x : Delayed.Item) : Prop where
  group : x.1.1 = (σ.arg.1.2.2.1 (o+b)).1
  target : x.1.2.1 = σ.target o
  length : x.1.2.2 = σ.elapsed o (b+1)
  delay : ∀ i, x.2 (σ.axes i).val = σ.delay o (b+1) i

structure Aligned (σ : Session F I) (o : ℕ) (u : Guides) : Prop where
  price : ∀ i, u.1 (σ.axes i).val = σ.charge o i
  head : ∀ i, u.2 (σ.axes i).val = (guides σ.arg o).2 (σ.axes i).val

theorem Timetable.packet (t : Timetable σ o b x) (v : Aligned σ o u)
    (m : Proportional (read σ.axes z) (read σ.axes (σ.upperInput o b))) :
    Bundled σ o b (Delayed.direct σ.arg.1.2.1 u x) z := by
  refine ⟨⟨?_,?_⟩,v.head,m⟩
  · intro i
    simp only [Delayed.direct,make,Delayed.shifted,tab_in _ _ (σ.axes i).isLt,
      t.delay,t.target,v.price,Session.gap]
  · exact congrArg (fun v : ℤ => 2*v) t.length

theorem Steady.away (g : Steady σ o b a) (h : ¬ σ.group (o+b) i) (w : k ≤ b+1) :
    σ.charge (o+k) i = σ.charge o i ∧ (σ.head (o+k) i ↔ σ.head o i) := by
  induction k with
  | zero => exact ⟨rfl,Iff.rfl⟩
  | succ k ih =>
    have r := g.signals k (by omega)
    have d : ¬ σ.group (o+k) i := fun u => h (g.mono (by omega) le_rfl u)
    rw [← Nat.add_assoc,σ.price_at r.valid r.selected,σ.head_at r.valid r.selected,
      ite_eq_right d,ite_eq_right d]
    exact ih (by omega)

end

/-! Relate the live state of the compressed program to the live state just before an original position. Only the common nonzero scalar of an input line may vary. -/
section
variable {τ : Delayed.Task F}

def batchedMap (τ : Delayed.Task F) (k : ℕ) :=
  Replace.seq false (ballot (τ.1.2.1,Delayed.plan τ) τ.1.2.2.2) (Delayed.data τ) k

def batchedColumn (τ : Delayed.Task F) (k : ℕ) :=
  batchedMap τ k (Delayed.data τ k)

def batchedChange (τ : Delayed.Task F) (k : ℕ) :=
  ballot (τ.1.2.1,Delayed.plan τ) τ.1.2.2.2 k (batchedColumn τ k)

structure InStep (σ : Session F I) (o : ℕ) (τ : Delayed.Task F) (k : ℕ) : Prop where
  width : τ.1.2.1 = σ.arg.1.2.1
  guides : Aligned σ o (Delayed.guides τ k)
  map : ∀ z : Mem F, ∀ i, batchedMap τ k z (σ.axes i).val =
    σ.inverseAt o z (σ.axes i).val

structure Block (σ : Session F I) (o b : ℕ) (τ : Delayed.Task F) (k : ℕ) : Prop where
  valid : k < τ.1.1
  time : Timetable σ o b (τ.1.2.2.1 k)
  bid : τ.1.2.2.2 k = σ.arg.1.2.2.2 o
  line : ∃ c : F, c ≠ 0 ∧ Delayed.data τ k = c • data σ.arg (o+b)

theorem InStep.input (u : InStep σ o τ k) (h : Block σ o b τ k) :
    Bundled σ o b (Delayed.plan τ k) (batchedColumn τ k) := by
  rw [Delayed.plan,u.width]
  apply h.time.packet u.guides
  obtain ⟨c,n,e⟩ := h.line
  refine ⟨c,n,fun i => ?_⟩
  change batchedColumn τ k (σ.axes i).val = _
  rw [batchedColumn,e,map_smul,Pi.smul_apply,u.map]
  rfl

theorem InStep.start (d : τ.1.2.1 = σ.arg.1.2.1) (h : τ.2.1 = σ.arg.2.1) :
    InStep σ 0 τ 0 := by
  refine ⟨d,?_,fun _ _ => rfl⟩
  change Aligned σ 0 τ.2.1
  rw [h]
  exact ⟨fun _ => rfl,fun _ => rfl⟩

end

/-! Quantitative consistency of the state transition, including eligibility priority for the following run. -/
section
variable {x : Delayed.Item} {u : Guides}

theorem Steady.realign (g : Steady σ o b a) (t : Timetable σ o b x)
    (v : Aligned σ o u) :
    Aligned σ (o+(b+1)) (Delayed.next σ.arg.1.2.1 u x (σ.axes a).val) := by
  have q := g.signals b le_rfl
  constructor
  · intro i
    have r : (σ.axes i).val = (σ.axes a).val ↔ i = a := by simp [Fin.val_inj]
    simp only [Delayed.next,Delayed.writeBack,amend,Delayed.shifted,tab_in _ _ (σ.axes i).isLt,
      t.group,t.length,t.delay,r,v.price]
    by_cases h : σ.group (o+b) i
    · rw [ite_eq_left h,ite_eq_left h]
      by_cases e : i = a
      · rw [ite_eq_left e,e,g.pivotPrice le_rfl,g.atZero.price,
          g.settled (Nat.zero_le b) (g.pin (Nat.zero_le b))]
        simp [Session.delay]
      rw [ite_eq_right e,g.otherPrice e le_rfl]
    · rw [ite_eq_right h,(g.away h le_rfl).1]
  · intro i
    apply Bool.eq_iff_iff.mpr
    change _ ↔ σ.head (o+(b+1)) i
    simp only [Delayed.next,Delayed.writeBack,amend,Delayed.shifted,tab_in _ _ (σ.axes i).isLt,
      Adaptive.many,t.group,v.head]
    by_cases h : σ.group (o+b) i
    · rw [ite_eq_left h,← Nat.add_assoc,σ.head_at q.valid q.selected,ite_eq_left h]
      simp [Fin.val_inj,Adaptive.many]
    · rw [ite_eq_right h,(g.away h le_rfl).2]
      rfl

end

/-! Refining the sequential execution by a single update preserves the prefix map, prices, and priority bits. -/
section
variable {τ : Delayed.Task F}

namespace InStep
variable (u : InStep σ o τ k) (h : Block σ o b τ k) (g : Steady σ o b a)

include u h g

theorem chosen : (batchedChange τ k).1 = (σ.axes a).val := by
  rw [batchedChange,u.width,ballot,h.bid]
  exact g.decision (u.input h)

theorem sumAt (i : I) : (batchedChange τ k).2 (σ.axes i).val =
    axis F i a - Streak.merge a (σ.series o a) (b+1) i := by
  rw [batchedChange,u.width]
  exact g.bundle_at (u.input h) rfl h.bid i

theorem forward : InStep σ (o+(b+1)) τ (k+1) := by
  refine ⟨u.width,?_,?_⟩
  · rw [Delayed.changed,ite_eq_left h.valid]
    change Aligned σ _ (Delayed.next τ.1.2.1 (Delayed.guides τ k)
      (τ.1.2.2.1 k) (batchedChange τ k).1)
    rw [u.chosen h g,u.width]
    exact g.realign h.time u.guides
  intro z i
  change chip (batchedChange τ k) (batchedMap τ k z) (σ.axes i).val = _
  rw [chip_at,u.chosen h g,u.sumAt h g,u.map,u.map,g.afterAt le_rfl,offset]
  ring

theorem output :
    ((Delayed.solve τ).1.1 k).1 = (σ.axes a).val ∧
    ∀ i, ((Delayed.solve τ).1.1 k).2 (σ.axes i).val =
      axis F i a - Streak.merge a (σ.series o a) (b+1) i := by
  have r : (Delayed.solve τ).1.1 k = batchedChange τ k :=
    ((Delayed.success τ).1 k h.valid).1
  rw [r]
  exact ⟨u.chosen h g,u.sumAt h g⟩

end InStep

/-! Induction over consecutive runs. The returned report of the paid algorithm is compared with the executed postorder program at the original indices. -/
section

structure Partitioned (σ : Session F I) (τ : Delayed.Task F)
    (cut len : ℕ → ℕ) : Prop where
  width : τ.1.2.1 = σ.arg.1.2.1
  start : τ.2.1 = σ.arg.2.1
  first : cut 0 = 0
  last : cut τ.1.1 = σ.arg.1.1
  next : ∀ k < τ.1.1, cut (k+1) = cut k + (len k + 1)
  group : ∀ k < τ.1.1, Block σ (cut k) (len k) τ k
  chain : ∀ k < τ.1.1, ∃ a, Steady σ (cut k) (len k) a

variable {cut len : ℕ → ℕ}

namespace Partitioned
variable (p : Partitioned σ τ cut len)
include p

theorem visit (w : k ≤ τ.1.1) : InStep σ (cut k) τ k := by
  induction k with
  | zero => rw [p.first]; exact InStep.start p.width p.start
  | succ k ih =>
    obtain ⟨a,g⟩ := p.chain _ w
    rw [p.next k w]
    exact (ih (by omega)).forward (p.group k w) g

theorem terminal : Aligned σ σ.arg.1.1 (Delayed.solve τ).2 := by
  rw [(Delayed.success τ).2,← p.last]
  exact (p.visit le_rfl).guides

theorem pinAt (w : k < τ.1.1) (u : r ≤ len k) :
    ((Delayed.solve τ).1.1 k).1 = σ.address (cut k+r) := by
  obtain ⟨a,g⟩ := p.chain _ w
  exact ((p.visit w.le).output (p.group _ w) g).1.trans (g.signals r u).selected.symm

end Partitioned

end

end

end

end NR53.Wedge.Spin
