import FastLDMI.Global.Finder.Difference

/-! # Inheritance of active rows and the leading cross-child matrix -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Finder
open Polar Bundle Arms Arbor
noncomputable section

variable {V U G T I K J : Type} [Fintype V] [Fintype U] [Fintype G] [DecidableEq V]
    [DecidableEq U] [DecidableEq G] [Field K]
namespace Quiet
open Unroll Replay
variable {P Q : Input V K} {C : V → Prop} {h k : V} {e : U → V}
    {L M O N A : Matrix V V K} {D : Finset V} {x : Bed V K} {y : Store V K}
    {l : ℤ} {q r : V → ℤ} {f g : V → K} {τ σ : Twig V K} {i j : V}
    {X : Prop} {B Z Y : Stripe V K} {s : Event V K} {act : Replay.Action V K}

/-- Slots, quotes, raw cross contacts of valuation zero and the stored
normalizing functional suffice to reuse local search data without recomputation. -/
structure Mirror (C : V → Prop) (h k : V) (f g : V → K) (x y : Bed V K) : Prop where
  head : k = h
  parts : ∀ i, C i → y.m i = x.m i
  quoted : ∀ i, C i → y.q i = x.q i
  row : ∀ i, C i → g i = f i
  contacts : ∀ i j, C i → C j → tight y.q y.B i j = tight x.q x.B i j

/-- The agreement compares all old and new children. Their ports need
not be identical in a branch intersected by the physical support. -/
inductive Retains (D : Finset V) : (V → Prop) → V → V → Twig V K → Twig V K → Prop
| point {C h} : Retains D C h h .point .point
| pair {C : V → Prop} {h} {L M O N : Matrix V V K}
    (quiet : (∀ i, C i → i ∉ D) → ∀ i j, C i → C j → O i j = L i j) :
    Retains D C h h (.pair L M) (.pair O N)
| fork {C h k l f g} {x y : Bed V K} {a b}
    (same : ∀ i j, C i → C j → (x.m i = x.m j ↔ y.m i = y.m j))
    (quiet : (∀ i, C i → i ∉ D) → Mirror C h k f g x y)
    (kids : ∀ i, C i → Retains D (region C x.m (x.m i)) (x.m i) (y.m i) (a (x.m i)) (b (y.m i))) :
    Retains D C h k (.fork l f x a) (.fork l g y b)

theorem Retains.head (w : Retains D C h k τ σ) (p : ∀ i, C i → i ∉ D) : k = h := by
  cases w with
  | fork _ t _ => exact (t p).head
  | _ => rfl

def Stable (P : Input V K) (D : Finset V) :=
  ∀ d, (∀ i ∈ d, i ∉ D) → P.paired id d → Reg P.mat d → cost P.pay d = 0 → d = ∅

theorem stable_firm {o : U} (u : Face P C h q L) (s : Span C e) (v : e o = h)
    (a : Alt P.mat) (b : Stable P D) (p : ∀ i, C i → i ∉ D) : Firm o (P.tile e q L) := by
  have t := u.good s _ v
  refine ⟨t,fun i x => (notMem_empty i x).elim,tile_empty (u.unit s) a,?_⟩
  intro d j R y z
  obtain ⟨m,r⟩ := (t.tight_empty j).mp ⟨R,y,z⟩
  have reg := ((screen_display (u.unit s) (skew_sub a e)).test t.iso _).mp m
  have w : ∀ i ∈ d.image e, i ∉ D := by
    intro i l
    obtain ⟨i,_,rfl⟩ := mem_image.mp l
    exact p _ (s.mem i)
  have x := b _ w (embedded_pair d j s.inj)
    ((reg_image (A := P.mat.submatrix e e) s.inj (fun _ _ _ _ => rfl)).mpr reg)
    (by rw [cost,sum_image s.inj.injOn]; exact r)
  simpa only [image_eq_empty] using x

end Quiet

end
end FastLDMI.Global.Finder
