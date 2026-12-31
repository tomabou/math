import Rank2.UniformForest.BalancedMeter

set_option autoImplicit false
namespace Rank2.UniformForest.Balanced
open Forest Forest.Vault Online

variable {I R : Type} {L G : I → Type} {V : I → Wire}
    {A : Wire} {l : List I} {view : R → I} {γ : ∀ i, G i → L i}
    {f : ∀ i, Flow A (fun _ : L i => V i)}
    {c b n h : ℕ}

structure Shape (B : Wire) (h : ℕ) where
  out : Wire
  wire : out=B
  fee : ℕ
  work : fee+32 ≤ 128*2^h

namespace Shape

@[macro_inline] def pair {B C : Wire} (x : Shape B h) (y : Shape C h) :
    Shape (Both B C) (h+1) where
  out := Both x.out y.out
  wire := congrArg₂ Both x.wire y.wire
  fee := x.fee+y.fee+32
  work := by
    have hx := x.work
    have hy := y.work
    rw [pow_succ]
    omega

@[macro_inline] def base (s : Slice view l) (he : l.length ≤ 2^0)
    (A : Wire) (actual : R → Wire) (hv : ∀ r, actual r = V (view r)) :
    Shape (skeleton A V 0 l) 0 := by
  have hs := s.length
  by_cases hz : s.size = 0
  · exact ⟨A,by rw [List.length_eq_zero_iff.mp (hs.symm.trans hz),skeleton],16,by decide⟩
  have ht : s.size = 1 := by change l.length ≤ 1 at he;omega
  exact ⟨Both (actual (s.head ht)) A,
    by rw [hv];exact congrArg (skeleton A V 0) (s.one ht).symm,
    64,by decide⟩

abbrev Visit (view : R → I) (A : Wire) (V : I → Wire) (h : ℕ) (l : List I) :=
  Slice view l → l.length ≤ 2^h → Shape (skeleton A V h l) h

@[macro_inline] def assemble (A : Wire) (actual : R → Wire) (hv : ∀ r, actual r = V (view r))
    (h : ℕ) : Visit view A V h l :=
  Guard.call (P:=Visit view A V h)
    (descend (P:=fun t => ∀ g : Guard (List I), Visit view A V t g.spec)
      (fun _ _ s he => base s he A actual hv)
      (fun t ih g s he =>
        pair
          (Guard.call (P:=Visit view A V t) (ih ()) (earlier g.spec) s.front (bound₁ he))
          (Guard.call (P:=Visit view A V t) (ih ()) (later g.spec) s.back (bound₂ he))) h) l

open OnlineLocal

@[macro_inline] def imagine (d : Layout view l) (A : Wire)
    (actual : R → Wire) (hv : ∀ r, actual r = V (view r)) :
    Shape (skeleton A V (levels l.length) l) (levels l.length) := by
  let s := Slice.full d
  let t := Layers.binary (s.size+1)
  have hs : t.val+1 = levels l.length := (depth s.size).trans (congrArg levels s.length)
  exact Eq.mp (congrArg (fun h => Visit view A V h l) hs)
    (assemble A actual hv (t.val+1)) s (levels_bound _)

end Shape
end Rank2.UniformForest.Balanced
