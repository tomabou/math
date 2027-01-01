import FastLDMI.Armed.Chain

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

open Small Isle
variable {τ : Twig V K} {A₀ : V → Prop}

theorem low_eq (z : Branch P A₀ h q L l f b M) (v : Branch P A₀ h q L l f b N)
    (i j) (a : A₀ i) (d : A₀ j) : M i j = N i j := by
  classical
  let k : Subtype A₀ := ⟨h,z.center⟩
  let s := Span.subtype A₀
  have y := (z.map s k rfl).symm.trans (v.map s k rfl)
  have u := fan_unit (z.row s (k:=k) rfl).unit
  have t := congrArg (fun R => (fan k (f ∘ Subtype.val))⁻¹ * R) y
  dsimp only at t
  rw [← Matrix.mul_assoc,nonsing_inv_mul _ u,Matrix.one_mul,← Matrix.mul_assoc,
    nonsing_inv_mul _ u,Matrix.one_mul] at t
  exact congrFun (congrFun t ⟨i,a⟩) ⟨j,d⟩

theorem agree_marked (t : Marked P D A₀ h q L τ) (g : Agrees A₀ q q L N) :
    Marked P D A₀ h q N τ := by
  cases t with
  | point => exact .point
  | pair => exact .pair
  | fork y a k =>
    refine .fork (y.congr g) ?_ k
    intro w I _ _ e s
    rw [g.tile s]; exact a w s

theorem kid_marked (t : Marked P D (inside C) h q L (.fork l f b a))
    (v : Branch P (inside C) h q L l f b M) (g : i ∈ sons C b.m) :
    Marked P D (inside (part C b.m i)) i b.q M (a i) := by
  cases t with
  | fork y _ k =>
    obtain ⟨s,d⟩ := mem_sons.mp g
    have r := k i s
    rw [d] at r
    rw [part_def]
    exact agree_marked r ⟨fun _ _ => rfl,fun i j a b => (low_eq y v i j a.1 b.1).symm⟩

theorem kid_real (t : Real P (inside C) h q L (.fork l f b a))
    (v : Branch P (inside C) h q L l f b M) :
    ∀ i, inside C i → Real P (region (inside C) b.m (b.m i)) (b.m i) b.q M (a (b.m i)) := by
  cases t with
  | fork y k =>
    intro i u
    exact (k i u).congr rfl ⟨fun _ _ => rfl,fun i j a b => (low_eq y v i j a.1 b.1).symm⟩


end
end FastLDMI.Armed
