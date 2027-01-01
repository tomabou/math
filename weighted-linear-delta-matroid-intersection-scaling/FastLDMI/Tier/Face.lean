import FastLDMI.Numeric.State

/-!
# Interpreting pending membership bits

Only the projected membership of an exposed pair may be observed. For a
sealed part the physical record saves its earlier membership bits and a
fee correction. Its mathematical witness need not agree with those
saved bits. Lifting the new projected data is sufficient to justify a
single step in the numerical proof, even when several parts are opened.
-/

open Finset LDMI LDMI.Check
open scoped symmDiff

namespace FastLDMI.Tier
open Numeric Scaling

structure Record (I : Type) where
  saved : Finset I
  visible : Finset I
  offset : ℤ

variable {I T K V : Type}

def weight (b : I → ℤ) (m : I → Mark) := marked b (fun i => (m i).z)

namespace Record

structure Fits (r : Record I) (w : I → ℤ) (o : Finset I) : Prop where
  fixed : ∀ i ∈ r.visible, i ∈ o ↔ i ∈ r.saved
  value : 2 * total w o = 2 * total w r.saved + r.offset

def Projects (r : Record I) (b : I → ℤ) (x : Face T I K) : Prop :=
  r.Fits (weight b x.marks) x.origin

variable {r s : Record I} {w a b : I → ℤ} {o : Finset I} {x : Face T I K}

theorem Fits.exposed (h : r.Fits w o) [Fintype I] (full : r.visible = univ) :
    o = r.saved :=
  Finset.ext fun i => h.fixed i (by rw [full]; exact mem_univ _)

variable [DecidableEq I]

theorem Fits.mask (h : r.Fits w o) : Disjoint (r.saved ∆ o) r.visible := by
  rw [disjoint_left]
  intro i z p
  have k := h.fixed i p
  simp [mem_symmDiff,k] at z

theorem Fits.local (h : r.Fits w o) (eq : ∀ i ∉ r.visible, a i = w i) :
    r.Fits a o := by
  have e : ∑ i ∈ r.saved ∆ o, change r.saved a i =
      ∑ i ∈ r.saved ∆ o, change r.saved w i := by
    apply sum_congr rfl
    intro i p
    rw [change,change,eq i (disjoint_left.mp h.mask p)]
  rw [sum_change,sum_change,xor_cancel] at e
  refine ⟨h.fixed,?_⟩
  have k := h.value
  unfold total at *
  omega

theorem Projects.watch (p : r.Projects b x) {U : Finset I} (e : U ⊆ r.visible) :
    r.Projects b (x.watch U) := by
  refine Fits.local p ?_
  intro i z
  simp [weight,marked,Face.watch,mt (@e i) z]

omit [DecidableEq I] in
theorem Projects.seal (p : r.Projects b x) (a : Finset I) (e : a ⊆ r.visible) :
    ({r with visible := a} : Record I).Projects b x :=
  ⟨fun i h => p.fixed i (e h),p.value⟩

variable [DecidableEq T]
variable (r : Record I) (x : Face T I K) (t : Finset T)

def balance (s : Record I) (b : I → ℤ) :=
  2 * total (weight b x.marks) s.saved + s.offset =
    2 * total (weight b x.marks) r.saved + r.offset + 2 * (∑ i ∈ t, x.chart.price i)

variable [Fintype T] [Fintype I] [Field K] (A : Mat (Axes T I) K)

def Available (b : I → ℤ) : Prop :=
  ∃ o, realization A (x.chart.live \ t) o ∧ r.Fits (weight b x.marks) o

variable {r x t A} {B : Tree T V}

theorem lift (p : r.Projects b x) (v : Valid A b B x) (a : t ⊆ x.chart.live)
    (z : r.balance x t s b) (u : s.Available x t A b) :
    ∃ M d, x.chart.Step t d M ∧ s.Projects b (x.pivot M t d) := by
  obtain ⟨o,k,f⟩ := u
  have q : x.chart.tight t (x.origin ∆ o) := by
    constructor
    · rw [v.origin.2,xor_cancel]
      have e : univ \ x.chart.live ∪ t = univ \ (x.chart.live \ t) := by ext; grind
      rw [e]
      exact ⟨a,k⟩
    · rw [v.signs.gap,xor_cancel]
      have old := p.value
      have new := f.value
      change total (weight b x.marks) o - total (weight b x.marks) x.origin - _ = 0
      unfold balance at z
      omega
  obtain ⟨M,m⟩ := q.step v.origin.1
  refine ⟨M,_,m,?_⟩
  simpa only [Projects,Face.pivot,xor_cancel] using f

theorem open_parts (p : r.Projects b x) (v : Valid A b B x)
    (z : r.balance x ∅ s b) (u : s.Available x ∅ A b) {observe : Bool} {U : Finset I}
    (sub : U ⊆ s.visible) (empty : observe = false → U = ∅) :
    ∃ y, x.Open observe y ∧ s.Projects b y ∧
      y.marks = fun i => if i ∈ U then Chart.record x.marks s.saved i else x.marks i := by
  obtain ⟨M,d,m,e⟩ := lift p v (empty_subset _) z u
  refine ⟨_,Or.inr ⟨M,d,U,m,empty,rfl⟩,e.watch sub,?_⟩
  ext i
  by_cases n : i ∈ U
  · simp [Face.watch,n,Chart.record,Bits.flag,show i ∈ x.origin ∆ d ↔ i ∈ s.saved from e.fixed i (sub n),Face.pivot]
  simp [Face.watch,n,Face.pivot]

theorem consume (p : r.Projects b x) (v : Valid A b B x) (a : t ⊆ x.chart.live)
    (two : t.card = 2) (z : r.balance x t s b) (u : s.Available x t A b)
    {observe : Bool} {U : Finset I}
    (sub : U ⊆ s.visible) (before : U ⊆ r.visible) (flipped : U ⊆ r.saved ∆ s.saved)
    (empty : observe = false → U = ∅) :
    ∃ y, x.Consume observe y ∧ s.Projects b y ∧
      y.marks = fun i => if i ∈ U then Chart.record x.marks s.saved i else x.marks i := by
  obtain ⟨M,d,m,e⟩ := lift p v a z u
  have h : U ⊆ d := by
    intro i n
    have j := p.fixed i (before n)
    have k : i ∈ x.origin ∆ d ↔ i ∈ s.saved := e.fixed i (sub n)
    have l := flipped n
    simp only [mem_symmDiff] at k l
    tauto
  refine ⟨_,Or.inr ⟨M,t,d,U,m,two,h,empty,rfl⟩,e.watch sub,?_⟩
  ext i
  by_cases n : i ∈ U
  · simp [Face.watch,n,Chart.record,Bits.flag,show i ∈ x.origin ∆ d ↔ i ∈ s.saved from e.fixed i (sub n),Face.pivot]
  simp [Face.watch,n,Face.pivot]

end Record

end FastLDMI.Tier
