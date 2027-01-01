import FastLDMI.Tier.Excess

/-!
# Exact obstruction times at an arbitrary intermediate scan

At terminals selected for a simultaneous move the displacement is
measured in physical half-units. Ties at a common position occur
precisely when that displacement equals a feasible numerical gap.
-/


open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier
open Polar Bundle Arbor Scaling
noncomputable section

variable {T I G K V : Type} [Fintype T] [Fintype I] [Fintype G]
    [DecidableEq T] [DecidableEq I] [DecidableEq G] [Field K]
    {A : Mat (Axes T I) K} {F : Polar.Layout T I G K}
    {t U : Finset T} {o d : Finset I} {p : T → ℤ} {w b : I → ℤ}
    {r : Record I} {S : Chart T I K}
    {P : Book (Axes T I) K} {x : Bed (Axes T I) K} {M : Polar.Change (Axes T I) K}


open Numeric Motion
variable {y : Numeric.Face T I K} {B : Numeric.Tree T V}
  {J : Finset (Axes T I)} {g : ℤ}
  {x' : Bed (Axes T I) K} {M' : Polar.Change (Axes T I) K}
  {i j : T} {R : Type} {f : Axes T I → R} {s : R → R → ℤ}
  {u : V → ℤ}

structure Signal (A : Mat (Axes T I) K) (b : I → ℤ) (B : Tree T V)
    (y : Numeric.Face T I K) (r : Record I) (P : Book (Axes T I) K)
    (x : Bed (Axes T I) K) (M : Polar.Change (Axes T I) K)
    (x' : Bed (Axes T I) K) (M' : Polar.Change (Axes T I) K)
    (t : Finset T) (u : V → ℤ) : Prop where
  before : Seat A r y.chart.live y.chart.price (weight b y.marks) P x M
  valid : Valid A b B y
  proj : r.Projects b y
  current : Layer P x' M' (Matrix.of A) (target y.chart.live r)
  live : t ⊆ y.chart.live
  delta : ∀ i ∈ t, x.q (inl i) = x'.q (inl i) + u (B.pos i)

structure Localized (B : Tree T V) (t : Finset T) (x : Bed (Axes T I) K)
    (f : Axes T I → R) (s : R → R → ℤ) : Prop where
  placed : Placed f s x
  pos : ∀ i j, f i ≠ f j → 0 < s (f i) (f j)
  separate : ∀ i ∈ t, ∀ j ∈ t, f (inl i) = f (inl j) → B.pos i = B.pos j


namespace Signal
variable (z : Signal A b B y r P x M x' M' t u)
include z

theorem active {c : ℤ} {w : Store (Axes T I) K}
    (e : x' = w.toBed) (k : ∀ i ∈ t, -u (B.pos i) % 2 = c % 2) :
    Active P.toInput w (terms I t) c := by
  refine ⟨z.before.singles _,?_⟩
  intro j h
  obtain ⟨i,p,rfl⟩ := mem_image.mp h
  have v := z.before.price _ (z.live p)
  change x.q (inl i) = -(2*y.chart.price i) at v
  have n := z.delta i p
  rw [e] at n
  have := k i p
  omega

theorem moved (a : i ∈ t) (p : j ∈ t) (n : i ≠ j) (same : B.pos i = B.pos j) :
    tied P (Matrix.of A) (target y.chart.live r) {inl i,inl j} x'.q ↔
      ∃ d, y.chart.valid {i,j} d ∧ y.chart.gap {i,j} d = u (B.pos i) := by
  have e : ({i,j} : Finset T) ⊆ y.chart.live := by have := z.live; grind
  have k : ({inl i,inl j} : Finset (Axes T I)) = terms I {i,j} := by simp [terms]
  rw [k]
  apply z.before.event z.valid z.proj e
  rw [term_fee,term_fee,sum_pair n,sum_pair n,z.delta _ a,z.delta _ p,← same]
  ring

theorem moving (loc : Localized B t x' f s) :
    Pivotable x'.m (tight x'.q x'.B) (terms I t) (inl i) ↔
      i ∈ t ∧ ∃ j ∈ t, i ≠ j ∧ B.pos i = B.pos j ∧
        ∃ d, y.chart.valid {i,j} d ∧ y.chart.gap {i,j} d = u (B.pos i) := by
  rw [z.current.pivotable (z.before.singles t),in_terms]
  refine and_congr_right fun a => ?_
  constructor
  · rintro ⟨k,p,n,v⟩
    obtain ⟨j,q,rfl⟩ := mem_image.mp p
    have d : i ≠ j := fun e => n (congrArg inl e)
    have e : terms I {i,j} = ({inl i,inl j} : Finset (Axes T I)) := by simp [terms]
    have b : Singles P.toInput {inl i,inl j} := e ▸ z.before.singles {i,j}
    have w := loc.separate i a j q (z.current.separate b loc.placed loc.pos v rfl)
    exact ⟨j,q,d,w,(z.moved a q d w).mp v⟩
  rintro ⟨j,p,n,w,v⟩
  exact ⟨_,(in_terms j).mpr p,fun e => n (inl.inj e),(z.moved a p n w).mpr v⟩

variable {D : Finset V}

theorem stopped (loc : Localized B t x' f s)
    (sel : ∀ i, i ∈ t ↔ i ∈ y.chart.live ∧ B.pos i ∈ D) :
    Stopped x'.m (tight x'.q x'.B) (terms I t) ↔
      ∀ v ∈ D, ¬B.AtGap y.chart v (u v) := by
  constructor
  · rintro h v p ⟨i,j,d,n,w,k,m,q⟩
    have a : i ∈ t := (sel _).mpr ⟨m.1 (by simp),w.symm ▸ p⟩
    have b : j ∈ t := (sel _).mpr ⟨m.1 (by simp),k.symm ▸ p⟩
    exact h _ ((z.moving loc).mpr ⟨a,j,b,n,w.trans k.symm,d,m,by rw [q,w]⟩)
  intro h k a
  obtain ⟨i,p,rfl⟩ := mem_image.mp a.1
  obtain ⟨_,j,q,n,w,d,m,v⟩ := (z.moving loc).mp a
  exact h _ ((sel _).mp p).2 ⟨i,j,d,n,rfl,w.symm,m,v⟩

end Signal

end
end FastLDMI.Tier
