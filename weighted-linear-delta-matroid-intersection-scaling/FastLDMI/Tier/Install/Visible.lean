import FastLDMI.Tier.Install.Stamp

/-! # The exposed indices and the array of paired coordinates -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}


def partners (r : Axis (Axes T I)) : Pulse (Axes T I → Axes T I) :=
  tab r fun j =>
    view j (fun i => ref (Sum.inl i)) fun v => do
      let z ← view v (fun i => ref (Sum.inr i)) (fun i => ref (Sum.inl i))
      ref (Sum.inr z)

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] in
theorem partners_val (r : Axis (Axes T I)) :
    (partners r).val = FastLDMI.mate := by
  funext i
  rcases i with _|(_|_) <;> rfl

omit [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] in
theorem partners_time (r : Axis (Axes T I)) :
    (partners r).time ≤ 4+r.len*16 := by
  apply tab_le r (n:=12); rintro (i|(i|i)) <;> simp [view,Sum.elim]

variable [DecidableEq K]

def seen (b : Axis I) (x : Traverse.State (Axes T I) K) :=
  mask b fun i => do
    let j ← ref (Sum.inl (β:=I) i)
    let k ← ref (Sum.inr (α:=T) j)
    let m ← ref x.m
    let h ← read m k
    let p ← forkAt x h
    test p (fun _ => ref false) (fun _ => ref true)

omit [Fintype T] [Fintype I] [DecidableEq T] in
theorem seen_val (b : Axis I) (x : Traverse.State (Axes T I) K) (i : I) :
    i ∈ (seen b x).val ↔ ¬folded (x.nodes (x.m (inr (inl i)))) := by
  simp [seen,mask_val,Axis.mem_bits,Pulse.read,test_val,Bool.eq_false_iff,(forkAt_spec ..).1]

omit [Fintype T] [Fintype I] [DecidableEq T] in
theorem accessible (b : Axis I) (x : Traverse.State (Axes T I) K) :
    Exposed x (seen b x).val := fun i => (seen_val b x i).mp

omit [Fintype T] [Fintype I] [DecidableEq T] in
theorem seen_time (b : Axis I) (x : Traverse.State (Axes T I) K) :
    (seen b x).time ≤ 4+b.len*52 := by
  apply mask_le b (n:=48); intro i
  simp only [bind_time,ref_time,ref_val,Pulse.read,test_time,ite_self]
  have h := (forkAt_spec x (x.m (inr (inl i)))).2
  omega


end
end FastLDMI.Tier.Install
