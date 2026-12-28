import WeightedEdmonds.Algorithm.Characteristic
import WeightedEdmonds.Algorithm.Recovery
import WeightedEdmonds.Algorithm.Resolver
import WeightedEdmonds.Compression.Reduction
import WeightedEdmonds.Model.Realization
import WeightedEdmonds.Model.Trace

/-! Field-independent strong time bounds with a rational bit peak for
the same charged execution.  The raw weight lengths are analysis-only. -/
noncomputable section
namespace Cost.Transport
open RCost WScaling.Polynomial

def StrongCorrect {d : ℕ} {K : Type} [Field K] (p : Prog) (c t : ℕ) (x : Raw d K) : Prop :=
  ∃ z : Option ℤ,
    (p.run (fun _ => 0) (Strong.input x)).out = output K z ∧
    Degree (weightedPencil x.C x.A x.w).det z ∧
    (p.run (fun _ => 0) (Strong.input x)).time ≤ (x.n + x.m + 2)^c ∧
    (p.run (fun _ => 0) (Strong.input x)).peak ≤ (x.size + 2)^t

def StrongRatPeak {d : ℕ} (p : Prog) (t : ℕ) (x : Raw d ℚ) : Prop :=
  (p.run Rational.height (Strong.input x)).peak ≤ (x.bits Rational.height + 2)^t

def StrongShared (d : ℕ) : Prop :=
  ∃ (p : Prog) (c t : ℕ), (∀ (K : Type) [Field K], ∀ x : Raw d K, StrongCorrect p c t x) ∧
    ∀ x : Raw d ℚ, StrongRatPeak p t x

end Cost.Transport

end

/-!
One input family contains the test fields for all candidate programs
and a copy of the rational field with its full height instrument. The
family index is not in the data supplied to the program. -/
noncomputable section
namespace Cost.Outer
open Transport RCost RCost.Strong WScaling.Polynomial

abbrev Fields := Cases (@StrongCorrect) (fun _ => True)
abbrev Target (i : Fields) := Ground (@StrongCorrect) (fun _ => True) i
abbrev Index := Option Fields

def K : Index → Type
  | none => ℚ
  | some i => Target i

instance base : ∀ i, Field (K i)
  | none => inferInstanceAs (Field ℚ)
  | some i => inferInstanceAs (Field (Target i))

def measure : ∀ i, K i → ℕ
  | none => Rational.height
  | some _ => fun _ => 0

def S : UCost.Spec := ⟨Index,K,base,measure,K,base,False⟩

abbrev Input (d : ℕ) := Σ i : Index, Raw d (K i)

def env (d : ℕ) : UCost.Env S (fun x : Input d => x.1) where
  data x := input x.2
  size x := x.2.n + x.2.m
  bits x := x.2.bits (measure x.1)
  le x := by unfold Raw.bits Raw.size; omega
  fiber _ h := h.elim
  fit := ⟨1,fun x => by rw [pow_one]; exact input_le _ _⟩

theorem order (d : ℕ) : UCost.Small (env d) (fun x => x.2.m) :=
  (UCost.Small.self _).mono fun _ => Nat.le_add_left ..

theorem labels (d : ℕ) : UCost.Small (env d) (fun x => x.2.n) :=
  (UCost.Small.self _).mono fun _ => Nat.le_add_right ..

theorem matrix (d : ℕ) : UCost.Bits (env d) (fun x => x.2.peak (measure x.1)) :=
  (UCost.Bits.self _).mono fun _ => Nat.le_add_left ..

end Cost.Outer

end

/-! Invoking the binary subprogram on computed data. -/
noncomputable section
namespace UCost
open Cost (Val Prog)

variable {S : Spec} {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {a : (x : X) → Val (S.K (χ x))}

/-- Run a fixed subprogram once on a computed argument. -/
theorem P.invoke (ha : P E a) (p : Prog)
    (ht : Small E (fun x => (p.run (S.H (χ x)) (a x)).time))
    (hb : Bits E (fun x => (p.run (S.H (χ x)) (a x)).peak)) :
    P E (fun x => (p.run (S.H (χ x)) (a x)).out) := by
  obtain ⟨q,hq,hv,hw⟩ := ha
  refine ⟨q.seq p,?_,?_,?_⟩
  · intro x
    simp only [Prog.run,Prog.series,hq]
  · simp only [Prog.run,Prog.series,hq]
    exact hv.add ht
  · simp only [Prog.run,Prog.series,hq]
    exact hw.max hb

end UCost

namespace Cost.Outer
open Transport RCost WScaling WScaling.Polynomial

variable {d : ℕ}

def Weak (p : Prog) (c t : ℕ) (d : ℕ) : Prop :=
  ∀ i, ∀ x : Raw d (K i), ∃ z : Option ℤ,
    (p.run (S.H i) x.encode).out = output (K i) z ∧
    Degree (weightedPencil x.C x.A x.w).det z ∧
    (p.run (S.H i) x.encode).time ≤ (x.size + 2)^c ∧
    (p.run (S.H i) x.encode).peak ≤ (x.bits (measure i) + 2)^t

theorem weak (h : Shared d) : ∃ p c t, Weak p c t d := by
  obtain ⟨p,c,t,hp,hq⟩ := h
  refine ⟨p,c,t,?_⟩
  intro i x
  obtain ⟨z,hz,hd,ht,hb⟩ := hp (K i) x
  have e := Trace.invariant (S.H i) (fun _ => 0) p x.encode
  refine ⟨z,e.1.trans hz,hd,e.2.le.trans ht,?_⟩
  cases i with
  | none => exact hq x
  | some i =>
    rw [show measure (some i) = fun _ => 0 from rfl,plain_bits]
    exact hb

theorem n_cost (d : ℕ) : UCost.N (env d) (fun x => x.2.n) :=
  ⟨(UCost.P.input _).fst,labels d⟩

theorem m_cost (d : ℕ) : UCost.N (env d) (fun x => x.2.m) :=
  ⟨(UCost.P.input _).snd.fst,order d⟩

theorem original (d : ℕ) :
    UCost.P (env d) (fun x => vector (K x.1) x.2.w) :=
  (UCost.P.input _).snd.snd.fst

theorem originalAccess (d : ℕ) : UCost.RCost.Access (env d) (fun x => x.2.w) :=
  RCost.vector_access (original d)

variable {Y : Type} {σ : Y → Input d} {D : UCost.Env S (fun y => (σ y).1)}
    {v : (y : Y) → Weight (σ y).2.n}

theorem reweight (e : UCost.From (env d) σ D)
    (hv : UCost.RCost.Access D v)
    (hh : UCost.N D (fun y => nb (norm (v y)))) :
    UCost.P D (fun y => (Strong.reweight (σ y).2 (v y)).encode) :=
  ((n_cost d).comp e).code.pair (((m_cost d).comp e).code.pair (hh.code.pair
    ((UCost.RCost.Access.array hv ((n_cost d).comp e)).pair
      ((UCost.P.input (env d)).snd.snd.snd.comp e))))

end Cost.Outer

end

/-! Every adaptive call constructs its actual input and pays for the
single shared weak program. The dispatcher is not an oracle operation. -/
noncomputable section
namespace Cost.Outer
open Transport RCost WScaling WScaling.Polynomial
variable {d : ℕ}

def determinant (x : Input d) : Poly x.2.n (K x.1) :=
  (pencil x.2.C x.2.A).det

theorem ask (h : Shared d) : Isolation.Ask (env d) determinant := by
  obtain ⟨p,c,t,hp⟩ := weak h
  intro Y σ D e v b hv hb small
  have hh := Strong.header_cost ((n_cost d).comp e) hv hb small
  let x (y : Y) := Strong.reweight (σ y).2 (v y)
  have ha : UCost.P D (fun y => (x y).encode) := reweight e hv hh
  have hs : UCost.Small D (fun y => (x y).size) :=
    (((labels d).comp e).add ((order d).comp e)).add hh.small
  have hw : UCost.Bits D (fun y => (x y).bits (measure (σ y).1)) :=
    hs.bits.add ((matrix d).comp e)
  choose z hz hd ht hw' using fun y => hp (σ y).1 (x y)
  refine ⟨z,?_,?_⟩
  · exact (ha.invoke p (((hs.add (.const 2)).pow c).mono ht)
      (((hw.add (.const 2)).pow t).mono hw')).congr hz
  · intro y
    unfold determinant
    rw [weight_pencil_det]
    exact hd y

set_option maxHeartbeats 550000 in
theorem task (u : Shared d) (s : Strong.ShortMachine S) (h : Isolation.Isolates d) :
    Isolation.Task (env d) determinant (fun x => x.2.w) := by
  obtain ⟨v,hv,hproof⟩ := Strong.compress (S := S) (E := env d)
    (w := fun x => x.2.w) s
    (n_cost d) (m_cost d) (originalAccess d)
  exact h (S := S) (X := Input d) (E := env d)
    (n := fun x => x.2.n) (m := fun x => x.2.m) determinant (fun x => x.2.w) v (n_cost d) (m_cost d)
    (originalAccess d) hv
    (fun x => (hproof x).1) (fun x => (hproof x).2) (fun x => pencil_total x.2.C x.2.A)
    (fun x i => (degree_le_rank x.2.C x.2.A i).trans (x.2.rk i)) (ask u)

end Cost.Outer

end

/-!
One strong program over all fields. The universal weak machine appears
as a literal subprogram in every adaptive evaluation. Its arithmetic
peak on the rationals, the integer preprocessing and every outer
iteration are charged in the same execution.
-/
noncomputable section
namespace Cost.Outer
open Transport RCost WScaling WScaling.Polynomial
variable {d : ℕ}

theorem publish (h : Isolation.Task (env d) determinant (fun x => x.2.w)) :
    StrongShared d := by
  obtain ⟨z,⟨p,hp,⟨c,hc⟩,hb⟩,hz⟩ := h
  obtain ⟨t,ht⟩ := hb
  have bound (i : Index) (x : Raw d (K i)) :
      (p.run (measure i) (Strong.input x)).peak ≤ (x.bits (measure i)+2)^t :=
    ht ⟨i,x⟩
  refine ⟨p,c,t,?_,fun x => bound none x⟩
  suffices test : ∀ i : Fields, ∀ x : Raw d (Target i), StrongCorrect p c t x by
    exact fun L _ => all_cases (@StrongCorrect) (fun _ => True) test L trivial
  intro i x
  let y : Input d := ⟨some i,x⟩
  refine ⟨z y,hp y,?_,hc y,?_⟩
  · rw [← weight_pencil_det]
    exact hz y
  · rw [← plain_bits x]
    exact bound (some i) x

end Cost.Outer

namespace Cost.Transport

theorem Shared.strong {d : ℕ} (u : Shared d)
    (s : RCost.Strong.ShortMachine Outer.S) (h : Isolation.Isolates d) :
    StrongShared d :=
  Outer.publish (Outer.task u s h)

end Cost.Transport

end

/-! A single proof for integral tests in every characteristic class.
In particular each exceptional case uses the same resolver as the
cofinite class and pays for its actual field operations. -/
noncomputable section
namespace UFast
open Cost.Transport Cost.Integral

abbrev Standard : Criterion := fun d K _ p c t (x : RCost.Raw d K) => Correct p c t x

open UCost.RCost.Physical in
theorem exceptions (d : ℕ) : ExactClass d := by
  intro b
  let P := fun n : ℕ => n = b
  let K := Ground Standard P
  obtain ⟨r,h⟩ := for_class d b
  have hr (i : (fieldSpec K).I) :
      (b = 0 ∧ large ((fieldSpec K).k i) r) ∨ ringChar ((fieldSpec K).k i) = b := by
    right
    change ringChar (RatFunc (K i)) = b
    rw [← Algebra.ringChar_eq (K i) (RatFunc (K i))]
    exact i.property
  obtain ⟨p,c,t,hp⟩ := UCost.RCost.Resolver.machine (d := d) (D := max 1 d)
    (h (fieldSpec K) hr) (lift K) (le_max_right ..)
  refine ⟨p,c,t,all_cases Standard P ?_⟩
  intro i x
  obtain ⟨z,ho,hz,hc,ht⟩ := hp i x
  exact ⟨z,ho,hz,hc,by rw [← plain_bits x]; exact ht⟩

open UCost.RCost.Mixed in
theorem shared (d : ℕ) : Shared d := by
  obtain ⟨r,h⟩ := for_class d 0
  let P := fun n : ℕ => n = 0 ∨ r < n
  let K := Ground Standard P
  have hr (i : (model K).I) : (0 = 0 ∧ large ((model K).k i) r) ∨ ringChar ((model K).k i) = 0 := by
    left
    refine ⟨rfl,?_⟩
    cases i with
    | none =>
      change large ℚ r
      exact Or.inl ringChar.eq_zero
    | some j =>
      change large (RatFunc (K j)) r
      unfold large
      rw [← Algebra.ringChar_eq (K j) (RatFunc (K j))]
      exact j.property
  obtain ⟨p,c,t,hp⟩ := UCost.RCost.Resolver.machine (d := d) (D := max 1 d)
    (h (model K) hr) (lift K) (le_max_right ..)
  apply shared_dispatch (r := r) (exceptions d)
  refine ⟨p,c,t,all_cases Standard P ?_,?_⟩
  · intro i x
    obtain ⟨z,ho,hz,hc,ht⟩ := hp (some i) x
    exact ⟨z,ho,hz,hc,by rw [← plain_bits x]; exact ht⟩
  · intro x
    obtain ⟨_,_,_,_,ht⟩ := hp none x
    exact ht

end UFast

end

section
/-! Compose characteristic dispatch and the single-machine
weight-compression, perturbation and scoring procedure. -/
namespace UFast
open Cost.Transport

theorem strong (d : ℕ) : StrongShared d :=
  (shared d).strong (RCost.Strong.shortMachine _) (Isolation.complete d)

end UFast

end
