import FastLDMI.Arms.TJ.Loom.Line

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

variable {ρ : Fin n → K}

theorem Links.extend (z : Links h B s D m c v tgt l N P)
    (a : March h B t (sites P) ∅) (y : Marked d s D m l N ρ) :
    ∃ r, blank (t ∩ erased D m s) r ∧ ∀ i : Fin n, l ≤ i.val → r ⬝ᵥ v i = ρ i := by
  induction z generalizing t with
  | nil => exact ⟨0,fun _ _ => rfl,fun i e => by omega⟩
  | @cons l N P X o b G pos z q p u ih =>
    change March h B t (X.site::sites P) ∅ at a
    obtain ⟨t,w,rfl,h,g⟩ := a.step
    obtain ⟨a,k,y⟩ := (marked_iff z q).mp y
    obtain ⟨r,v₁,v₂⟩ := z.fit w q p k a
    obtain ⟨f,f₁,f₂⟩ := ih g y
    let x := fun i => if i ∈ X.site.zone then r i else f i
    have e : ∀ i ∈ X.site.zone, x i = r i := fun _ m => if_pos m
    have n : ∀ i ∈ t, x i = f i :=
      fun _ m => if_neg (fun y => disjoint_left.mp h.disjoint y m)
    refine ⟨x,?_,?_⟩
    · intro i m
      obtain ⟨b,y⟩ := mem_inter.mp m
      rcases mem_union.mp b with m|m
      · exact (e i m).trans (v₁ _ (mem_inter.mpr ⟨m,y⟩))
      exact (n i m).trans (f₁ _ (mem_inter.mpr ⟨m,y⟩))
    intro i d
    by_cases c : l+(b+1) ≤ i.val
    · exact (same_dot (u.supported g c) n).trans (f₂ _ c)
    have b := (q.full _).mpr ⟨d,lt_of_not_ge c⟩
    exact (same_dot (support (p.inlet z.rule) w b) e).trans (v₂ _ b)

theorem Links.image (z : Links h B s D m c v tgt 0 N P)
    (a : March h B s (sites P) ∅) :
    Shield.Image (erased D m s) v (openSet d s D m N n).result := by
  refine ⟨fun r w => marked_zero.mp (z.restrict a Subset.rfl w),?_⟩
  intro ρ y
  obtain ⟨r,k,t⟩ := z.extend a (marked_zero.mpr y)
  exact ⟨r,fun i m => k _ (mem_inter.mpr ⟨(mem_filter.mp m).1,m⟩),
    funext (fun _ => t _ (Nat.zero_le _))⟩

end Loom

end
end FastLDMI.Arms.TJ
