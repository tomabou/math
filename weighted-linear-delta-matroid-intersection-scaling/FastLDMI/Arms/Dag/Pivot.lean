import FastLDMI.Arms.Dag.Last

/-! # Column operations for a comparison -/
open Finset
namespace FastLDMI.Arms.Dag
open Col

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Col I K} {x y z u v p : Col I K} {s t w A L J : Finset I} {i j : I}

def Col.mask (x : Col I K) (s : Finset I) : Col I K :=
  ⟨x.f,x.e,fun i => if i ∈ s then 0 else x.r i⟩

def Col.difference (x y : Col I K) (i : I) := x.blend y 1 (-(x.r i / y.r i))

section
omit [Fintype I]

theorem Last.swap (a : Last L x y i) : Last L y x i :=
  ⟨a.1,a.2.1.symm,fun _ n k => a.2.2 _ n k.symm⟩

omit [LinearOrder I] in
theorem Col.diff_at (x y : Col I K) (i j : I) :
    (x.difference y i).r j = x.r j - (x.r i / y.r i) * y.r j := by
  simp [difference,blend,sub_eq_add_neg]

omit [LinearOrder I] in
theorem Col.diff_zero (x : Col I K) (n : y.r i ≠ 0) :
    (x.difference y i).r i = 0 := by
  rw [diff_at,div_mul_cancel₀ _ n,sub_self]

theorem Last.diff (a : Last L x y i) (n : y.r i ≠ 0) :
    Last L y (x.difference y i) i := by
  refine ⟨a.1,.inl n,fun j m e => a.2.2 j m ?_⟩
  by_contra! k
  exact e.elim (fun z => z k.2) (fun z => z (by rw [diff_at,k.1,k.2,mul_zero,sub_zero]))

theorem Ratio.mask (m : Ratio L p (x.mask s)) (n : J ⊆ L)
    (z : Disjoint J s) : Ratio J p x := by
  obtain ⟨a,b,c,e⟩ := m
  exact ⟨a,b,c,fun i k => by simpa [Col.mask,disjoint_left.mp z k] using e _ (n k)⟩

omit [LinearOrder I] in
theorem Ratio.restore (m : Ratio L p (x.difference y i))
    (n : Ratio L p y) : Ratio L p x := by
  obtain ⟨a,f,e,d⟩ := m
  obtain ⟨b,g,k,r⟩ := n
  simp only [Col.difference,blend,one_mul,neg_mul,one_smul,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul] at f e d
  refine ⟨a + (x.r i/y.r i)*b,?_,?_,fun j n => ?_⟩
  · linear_combination f + (x.r i/y.r i) * g
  · linear_combination e + (x.r i/y.r i) * k
  linear_combination d j n + (x.r i/y.r i) * r j n

end

omit [LinearOrder I] in
theorem Two.diff (M : I → Col I K) (w : Finset I) (x y : Col I K) (i : I) :
    Two M w x y ↔ Two M w y (x.difference y i) := by
  refine ⟨fun a u e b z => a u e ?_ b,fun a u e b z => a u e z ?_⟩
  · simpa [difference,eval_blend,b] using z
  simp [difference,eval_blend,z,b]

theorem Opt.diff (i : I) (a : Opt M L y (x.difference y i) w) : Opt M L x y w :=
  a.change (fun t _ => (Two.diff M t x y i).symm)

theorem Opt.unmask (o : Ordered M) (c : Clan M A L s p)
    (a : Opt M L (x.mask s) p w) : Opt M L x p w :=
  a.ignore o c rfl rfl (fun _ k => if_neg (mem_sdiff.mp k).2)

end FastLDMI.Arms.Dag
