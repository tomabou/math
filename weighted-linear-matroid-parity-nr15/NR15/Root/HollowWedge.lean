import NR15.Root.HollowScreen

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

theorem orient (a : Alt K) (p x y f : I → F) :
    link K (x - (f ⬝ᵥ x) • p) (y - (f ⬝ᵥ y) • p) =
    link K x y - Flag.det f (emits K p) x y := by
  rw [link,mulVec_sub,mulVec_smul,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    dotProduct_smul,dotProduct_smul,smul_dotProduct,smul_dotProduct,
    a p,smul_zero,smul_zero,sub_zero,a.skew x p,
    Flag.det,emits_read,emits_read,link]
  simp only [smul_eq_mul]
  ring

theorem difference (a : Alt K) (b : Alt B) (w : End S f p)
    (z : ∀ x y, Unseen S f x → Unseen S f y → link B x y = link K x y)
    (m : On S x) (n : On S y) :
    link B x y - link K x y = Flag.det f (emits B p - emits K p) x y := by
  have t := z _ _ (w.correction m) (w.correction n)
  rw [orient a, orient b] at t
  simp only [Flag.det,sub_dotProduct] at t ⊢
  linear_combination t

theorem wedge (a : Alt K) (u : Flat K S) (v : Hit K S f g)
    (z : ∀ x y, On S x → On S y →
      link B x y - link K x y = Flag.det f g x y) : Nonsingular B S := by
  intro x m c
  have p : Rad B S x := ⟨m,c⟩
  have w (y) (h : Rad K S y) : Flag.det f g y x = 0 := by
    rw [← z _ _ h.1 m,link,link,p.dot h.1,h.ann a m,sub_zero]
  obtain ⟨y,r,t⟩ := v.ray u
  have k := w _ r.rad
  rw [Flag.det,r.orth,zero_mul,zero_sub,neg_eq_zero] at k
  have j := (mul_eq_zero.mp k).resolve_left t
  obtain ⟨q,l,n⟩ := r.witness u
  have e := w _ l
  rw [Flag.det,j,mul_zero,sub_zero] at e
  have o := (mul_eq_zero.mp e).resolve_left n
  refine v x (rad_of_link m ?_) j o
  intro y h
  have d := z y _ h m
  rw [Flag.det,j,o,mul_zero,mul_zero,sub_zero,link,p.dot h,zero_sub,neg_eq_zero] at d
  exact d

end NR15.Root.Hollow
