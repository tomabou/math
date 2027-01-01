import FastLDMI.Arms.SurveyPad

/-! # Transport of a survey to or from a subarray

The packed coordinates can be arbitrary injectively named physical
axes. The only requirement on the names is compatibility with the hub.
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar

variable {I V K : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {g : I → I} {B : Matrix V V K} {s t u : Finset V}
    {p : I → V} {a b : Finset I} {i j : I} {v : V} {x : I → K} {f r : V → K}

structure Frame (h : V → V) (g : I → I) (s : Finset V) (p : I → V) : Prop where
  inj : Function.Injective p
  full : univ.image p = s
  pair : ∀ i, p (g i) = h (p i)

def expand (p : I → V) (x : I → K) : V → K := ∑ i, x i • Star.unitVec K (p i)

def mat (B : Matrix V V K) (p : I → V) : Matrix I I K := Matrix.of (fun i j => B (p i) (p j))

namespace Frame

section
omit [Fintype V] [DecidableEq I] [Field K]

theorem mem (d : Frame h g s p) (i : I) : p i ∈ s :=
  d.full ▸ mem_image_of_mem p (mem_univ i)

theorem onto (d : Frame h g s p) (m : v ∈ s) : ∃ i, p i = v := by
  rw [← d.full] at m
  obtain ⟨i,_,e⟩ := mem_image.mp m
  exact ⟨i,e⟩

theorem binary (d : Frame h g s p) (b : Binary h) (q : Whole h s) : Binary g := by
  refine ⟨fun i => d.inj (by rw [d.pair,d.pair,b.fix]),fun i => ?_⟩
  obtain ⟨j,⟨e,w⟩,y⟩ := b.other (p i)
  obtain ⟨t,rfl⟩ := d.onto (q _ (d.mem i) j e)
  refine ⟨t,⟨d.inj (by rw [d.pair,d.pair,e]),fun m => w (by rw [← d.pair,m])⟩,?_⟩
  rintro k ⟨u,v⟩
  apply d.inj
  exact y _ ⟨by rw [← d.pair,u,d.pair],fun m => v (d.inj (by rw [d.pair,m]))⟩

theorem whole (d : Frame h g s p) (w : Whole h s) (y : Whole g a) :
    Whole h (a.image p) := by
  intro i m j e
  obtain ⟨l,n,rfl⟩ := mem_image.mp m
  obtain ⟨k,rfl⟩ := d.onto (w _ (d.mem _) _ e)
  exact mem_image.mpr ⟨k,y _ n _ (d.inj (by rw [d.pair,d.pair,e])),rfl⟩

end

omit [Fintype V] in
theorem expand_eq (d : Frame h g s p) (x : I → K) (i : I) :
    expand p x (p i) = x i := by
  simp [expand,Finset.sum_apply,Star.delta,d.inj.eq_iff]

omit [DecidableEq I] [Fintype V] in
theorem expand_supp (p : I → V) (m : Supp a x) : Supp (a.image p) (expand p x) := by
  intro v h
  rw [expand,Finset.sum_apply]
  refine sum_eq_zero (fun i _ => ?_)
  by_cases y : i ∈ a
  · have e : p i ≠ v := fun e => h (mem_image.mpr ⟨i,y,e⟩)
    simp [Ne.symm e]
  simp [m i y]

omit [Fintype V] [DecidableEq I] in
theorem contract_supp (d : Frame h g s p) (m : Supp (a.image p) f) :
    Supp a (f ∘ p) := by
  intro i h
  apply m
  intro e
  obtain ⟨j,m,y⟩ := mem_image.mp e
  exact h (d.inj y ▸ m)

omit [Fintype V] in
theorem inverse (d : Frame h g s p) (w : Supp s f) : expand p (f ∘ p) = f := by
  ext v
  by_cases h : v ∈ s
  · obtain ⟨i,rfl⟩ := d.onto h
    exact d.expand_eq _ _
  rw [w _ h]
  have y : Supp univ (f ∘ p) := fun _ m => (m (mem_univ _)).elim
  exact expand_supp p y _ (d.full.symm ▸ h)

end Frame

omit [DecidableEq I] in
theorem dot_expand (p : I → V) (x : I → K) (r : V → K) :
    r ⬝ᵥ expand p x = (r ∘ p) ⬝ᵥ x := by
  rw [expand,dotProduct_sum]
  simp only [dotProduct_smul,Star.dot_unit,smul_eq_mul]
  simp only [dotProduct,Function.comp_apply,mul_comm]

omit [DecidableEq I] in
theorem mul_expand (B : Matrix V V K) (p : I → V) (x : I → K) (i : I) :
    (B *ᵥ expand p x) (p i) = (mat B p *ᵥ x) i := dot_expand _ _ _

end FastLDMI.Arms.Coordinates

/-! # Transport kernels and two-source tests -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar

variable {I V K : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {g : I → I} {B : Matrix V V K} {s t u : Finset V}
    {p : I → V} {a b : Finset I} {i j : I} {v : V} {x : I → K} {f r : V → K}

namespace Frame

omit [Fintype V] [DecidableEq I] [Field K] in
theorem sub (d : Frame h g s p) (a : Finset I) : a.image p ⊆ s :=
  fun _ m => by obtain ⟨i,_,rfl⟩ := mem_image.mp m;exact d.mem i

theorem kernel (d : Frame h g s p) :
    KernelTest (mat B p) a (f ∘ p) (r ∘ p) ↔ KernelTest B (a.image p) f r := by
  constructor
  · intro z x α β w a₁ a₂ e
    have u := d.inverse (w.mono (d.sub _))
    obtain ⟨k,y⟩ := z (x ∘ p) α β (d.contract_supp w)
      (by rw [← dot_expand,u];exact a₁) (by rw [← dot_expand,u];exact a₂)
      (fun i n => by
        rw [← mul_expand,u]
        exact e _ (mem_image_of_mem p n))
    rw [k] at u
    exact ⟨by simpa [expand] using u.symm,y⟩
  intro z x α β w a₁ a₂ e
  obtain ⟨k,y⟩ := z (expand p x) α β (expand_supp p w)
    (by rw [dot_expand];exact a₁) (by rw [dot_expand];exact a₂)
    (fun i n => by
      obtain ⟨j,u,rfl⟩ := mem_image.mp n
      rw [mul_expand];exact e _ u)
  exact ⟨funext (fun i => by rw [← d.expand_eq x i,k];rfl),y⟩

omit [DecidableEq I] [Fintype V] [Field K] in
theorem inverse_set (d : Frame h g s p) (m : t ⊆ s) (w : Whole h t) :
    ∃ a, Whole g a ∧ a.image p = t := by
  refine ⟨univ.filter (fun i => p i ∈ t),?_,?_⟩
  · intro i y j e
    exact mem_filter.mpr ⟨mem_univ _,w _ (mem_filter.mp y).2 _
      (by rw [← d.pair,e,d.pair])⟩
  ext v
  constructor
  · intro n
    obtain ⟨i,z,rfl⟩ := mem_image.mp n
    exact (mem_filter.mp z).2
  intro n
  obtain ⟨i,rfl⟩ := d.onto (m n)
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,n⟩)

theorem hit_full (d : Frame h g s p) (m : Whole h s) :
    hit g (mat B p) univ (f ∘ p) (r ∘ p) ↔ hit h B s f r := by
  constructor
  · rintro ⟨a,_,w,z⟩
    exact ⟨a.image p,d.sub _,d.whole m w,d.kernel.mp z⟩
  rintro ⟨t,u,w,z⟩
  obtain ⟨a,n,rfl⟩ := d.inverse_set u w
  exact ⟨a,subset_univ _,n,d.kernel.mpr z⟩

theorem hit_part (d : Frame h g s p) (m : Whole h s)
    (z : hit g (mat B p) a (f ∘ p) (r ∘ p)) : hit h B (a.image p) f r := by
  obtain ⟨b,w,n,k⟩ := z
  exact ⟨b.image p,image_mono _ w,d.whole m n,d.kernel.mp k⟩

end Frame
end FastLDMI.Arms.Coordinates

/-! # Lifting normalized saturated components -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar

variable {I V K : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {g : I → I} {B : Matrix V V K} {s t u : Finset V}
    {p : I → V} {a b : Finset I} {i j : I} {v : V} {x : I → K} {f r : V → K}

variable {X Y : Site I K}

def lift (p : I → V) (X : Site I K) : Site V K :=
  ⟨X.zone.image p,p X.pivot,expand p X.normal⟩

namespace Frame

omit [Fintype V] in
theorem pull (d : Frame h g s p) (x : I → K) : expand p x ∘ p = x :=
  funext (d.expand_eq x)

omit [Fintype V] in
theorem off (d : Frame h g s p) : (lift p X).off f ↔ X.off (f ∘ p) := by
  constructor
  · intro z i m
    have b := z (p i) (mem_image_of_mem p m)
    simpa [lift,d.expand_eq] using b
  intro z v m
  obtain ⟨i,b,rfl⟩ := mem_image.mp m
  simpa [lift,d.expand_eq] using z i b

theorem active (d : Frame h g s p) (w : Whole h s)
    (z : X.Active g (mat B p)) : (lift p X).Active h B := by
  refine ⟨d.whole w z.whole,mem_image_of_mem _ z.mem,?_,fun r m => ?_⟩
  · exact (d.expand_eq _ _).trans z.one
  apply d.hit_part w
  rw [lift,d.pull]
  exact z.power _ (fun n => m (d.off.mpr n))

theorem inside (d : Frame h g s p) (n : (lift p X).inside f) : X.inside (f ∘ p) := by
  refine ⟨d.contract_supp n.1,?_⟩
  rw [← d.pull X.normal,← dot_expand,d.inverse (n.1.mono (d.sub _))]
  exact n.2

theorem pull_mul (d : Frame h g s p) (n : Supp s f) :
    (B *ᵥ f) ∘ p = mat B p *ᵥ (f ∘ p) := by
  ext i
  rw [Function.comp_apply,← mul_expand,d.inverse n]

theorem orth (d : Frame h g s p) (z : X.orth Y (mat B p)) :
    (lift p X).orth (lift p Y) B := by
  intro f n
  rw [d.off,d.pull_mul (n.1.mono (d.sub _))]
  exact z _ (d.inside n)

end Frame
end FastLDMI.Arms.Coordinates

/-! # The packed scan has exactly the physical survey contract -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar

variable {I V K : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {g : I → I} {B : Matrix V V K} {s t u : Finset V}
    {p : I → V} {a b : Finset I} {i j : I} {v : V} {x : I → K} {f r : V → K}

variable {J : Type} {X : J → Site I K} {D : Finset J}

namespace Frame

theorem survey (d : Frame h g s p) (c : Clean h B s)
    (w : Survey g (mat B p) univ (f ∘ p) X D) :
    Survey h B s f (lift p ∘ X) D := by
  constructor
  · refine ⟨c,fun _ _ => d.sub _,fun i m => d.active c.whole (w.active i m),?_,
      fun i m j n z => d.orth (w.orth i m j n z)⟩
    intro i m j n z
    refine disjoint_left.mpr (fun x a b => ?_)
    obtain ⟨l,h,rfl⟩ := mem_image.mp a
    obtain ⟨k,u,e⟩ := mem_image.mp b
    exact disjoint_left.mp (w.disjoint _ m _ n z) h (d.inj e ▸ u)
  · intro i m
    exact d.off.mpr (w.source i m)
  · intro v y k
    obtain ⟨i,rfl⟩ := d.onto y
    exact w.off i (mem_univ _) (fun j n a => k j n (mem_image_of_mem _ a))
  · intro v y k j m x z
    obtain ⟨i,rfl⟩ := d.onto y
    have a := w.vanish i (mem_univ _) (fun j n a => k j n (mem_image_of_mem _ a)) j m _
      (d.inside z)
    rw [← d.pull_mul (z.1.mono (d.sub _))] at a
    exact a
  intro r
  rw [← d.hit_full c.whole,w.exact]
  simp only [Function.comp_apply,d.off]

end Frame
end FastLDMI.Arms.Coordinates

/-! # Clean restrictions in packed coordinates -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Coordinates
open Polar

variable {I V K : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {g : I → I} {B : Matrix V V K} {s t u : Finset V}
    {p : I → V} {a b : Finset I} {i j : I} {v : V} {x : I → K} {f r : V → K}


theorem Frame.clean (d : Frame h g s p) (c : Clean h B s) :
    Clean g (mat B p) univ := by
  refine ⟨d.binary c.binary c.whole,⟨fun i => c.alt.diag _,fun i j => c.alt.skew _ _⟩,
    Whole.univ _,fun a _ w u => ?_⟩
  have k : Reg B (a.image p) := by
    intro f z
    have j := d.inverse (z.1.mono (d.sub _))
    have y : Null (mat B p) a (f ∘ p) := by
      refine ⟨d.contract_supp z.1,fun i n => ?_⟩
      change (mat B p *ᵥ (f ∘ p)) i = 0
      rw [← mul_expand,j]
      exact z.2 _ (mem_image_of_mem p n)
    rw [show f ∘ p = 0 from funext (u _ y)] at j
    intro i
    simpa [expand] using congrFun j.symm i
  exact Finset.image_eq_empty.mp (c.none _ (d.sub _) (d.whole c.whole w) k)

end FastLDMI.Arms.Coordinates
