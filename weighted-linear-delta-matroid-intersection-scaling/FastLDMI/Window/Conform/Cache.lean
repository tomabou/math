import FastLDMI.Window.Conform.Mirror

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional
noncomputable section
namespace Conform
variable {V U K : Type} [Fintype V] [Fintype U] [DecidableEq V] [DecidableEq U] [Field K]
  {i j h k : V} {a b : U} {l t : ℤ} {p q r : V → ℤ} {f g : V → K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K}
  {C D : V → Prop} {m d : V → V} {e : U → V} {x y : Store V K}

namespace Mirror
variable (v : Mirror P Y x y A)
include v

theorem cache (p : Closed x.m C) (u : Cache P Y C x M) :
    Tier.Cache P Y C y (Polar.basis A*M) := by
  classical
  have f (i : V) (z : C i) :
      Stored P Y (Arbor.region C y.m (y.m i)) (y.m i) y.q (Polar.basis A*M) (y.nodes (y.m i)) := by
    rw [closed_clan (v.closed p) z,v.clans]
    apply v.lift
    rw [← closed_clan p z]
    exact u.stored i z
  have a := v.alt p u (Span.subtype C)
  refine ⟨⟨fun _ _ => v.fixed _,fun i z => (f i z).face,?_,?_,?_,?_,?_⟩,f⟩
  · intro i j s t n
    rw [mul_apply] at n
    obtain ⟨h,_,d⟩ := exists_ne_zero_of_sum_ne_zero n
    have l : x.m (slot i) = x.m (slot h) := v.aligned.basis (left_ne_zero_of_mul d)
    exact (v.labels _ _).mp (l.trans (u.block _ _ ((p l).mp s) t (right_ne_zero_of_mul d)))
  · intro i j s t n
    obtain ⟨h,k,b,c,w,l,r⟩ := v.around n
    exact le_trans (neg_le_neg l) ((u.price _ _ ((p b).mpr s) ((p c).mpr t) w).trans r)
  · exact fun i j s t => a.skew ⟨i,s⟩ ⟨j,t⟩
  · exact fun i s => a.diag ⟨i,s⟩
  · intro i j s t n m
    obtain ⟨h,k,b,c,w,-⟩ := v.around n
    exact u.border _ _ ((p b).mpr s) ((p c).mpr t) w
      (b.trans (((v.labels _ _).mpr m).trans c.symm))

end Mirror

/-- The local facts used during descent. Cross-component prices may
fail at an intermediate cut. -/
structure Skin (P : Book V K) (Y : Tier.Bin V K) (x : Store V K) : Prop where
  fixed : ∀ i, x.m (x.m i) = x.m i
  bare : ∀ i j, x.m i = x.m j → x.B i j = 0
  stored : ∀ i, ∃ M, Stored P Y (clan x.m i) (x.m i) x.q M (x.nodes (x.m i))

namespace Skin

theorem init (u : Cache P Y All x M) : Skin P Y x := by
  refine ⟨fun i => u.fixed i trivial,?_,?_⟩
  · exact fun _ _ n => of_not_not (fun k => u.border _ _ trivial trivial k n)
  intro i; refine ⟨M,?_⟩
  rw [← closed_clan (closed_all x.m) (show All i from trivial)]
  exact u.stored i trivial

theorem moved (a : Skin P Y x) (v : Mirror P Y x y A) : Skin P Y y := by
  refine ⟨v.fixed,?_,?_⟩
  · intro i j e
    by_contra n
    obtain ⟨h,k,b,c,w,-⟩ := v.around n
    exact w (a.bare _ _ (b.trans (((v.labels _ _).mpr e).trans c.symm)))
  intro i
  rw [v.clans]
  obtain ⟨M,h⟩ := a.stored i
  exact ⟨_,v.lift _ _ h⟩

end Skin

end Conform

end
end FastLDMI.Gliding
