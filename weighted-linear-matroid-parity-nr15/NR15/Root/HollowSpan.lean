import NR15.Root.HollowRoom

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Hollow
open NR53 NR15.Run Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur

variable {F I O J : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype O] {K B : Matrix I I F} {S T U Q R : Finset I}
    {f g h x y a b c p z : I → F} {r : F} {i k : I}
    {v : J → I → F} {u : O → I → F} {d : J → F} {H : Matrix O J F}

variable {E : J → Finset I} {s : J → I → F}

theorem on_scale (q : On S x) (r : F) : On S (r • x) :=
  fun i m => by rw [Pi.smul_apply,q _ m,smul_zero]

theorem rad_of_unseen (a : Alt K) (h : On S x)
    (m : ∀ y, Unseen S f y → link K y x = 0) (w : Rad K S p) (k : f ⬝ᵥ p ≠ 0) :
    Rad K S x := by
  apply rad_of_link h
  intro y u
  let t := (f ⬝ᵥ y)/(f ⬝ᵥ p)
  have z := m _ ⟨u.sub (on_scale w.1 t), by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ k,sub_self]⟩
  rwa [link,sub_dotProduct,smul_dotProduct,w.ann a h,smul_zero,sub_zero] at z

def UnitTip (S : Finset I) (f : I → F) := S.card = 1 ∧ f = 0

theorem unit_rad (a : Alt K) (h : S.card = 1) (p : On S x) : Rad K S x := by
  obtain ⟨i,rfl⟩ := card_eq_one.mp h
  refine ⟨p,fun k m => ?_⟩
  obtain rfl := mem_singleton.mp m
  change ∑ j, K k j * x j = 0
  apply sum_eq_zero
  intro j _
  by_cases w : j = k
  · rw [w,a.diagonal,zero_mul]
  rw [p _ (by simpa using w),mul_zero]

theorem Rooms.span (b : Rooms K Q E s u) (a : Alt K)
    (r : ∀ j, Ray K (E j) (s j) (v j))
    (d : ∀ j, Flat K (E j) ∨ UnitTip (E j) (s j))
    (z : Kernel K Q u x) : ∃ d, x = mix v d := by
  have c (j : J) : ∃ t : F, trim (E j) x = t • v j := by
    obtain ⟨m,k⟩ := b.piece z j
    refine (r j).gen _ ?_ m.2
    rcases d j with h|h
    · obtain ⟨p,l,e⟩ := (r j).witness h
      exact rad_of_unseen a m.1 k l e
    exact unit_rad a h.1 m.1
  choose t ht using c
  refine ⟨t, (b.expand z.1 z.2.1).trans ?_⟩
  ext i
  rw [Finset.sum_apply]
  exact sum_congr rfl (fun j _ => by rw [ht j]; rfl)

theorem unit_ray (a : Alt K) (i : I) : Ray K {i} 0 (axis F i) := by
  have r : On {i} (axis F i) := On.single (mem_singleton_self _) _
  refine ⟨unit_rad a (card_singleton _) r,zero_dotProduct _,?_,?_⟩
  · intro e
    have t := congrFun e i
    simp [axis] at t
  intro y q _
  refine ⟨y i,?_⟩
  ext j
  by_cases w : j = i
  · simp [w,axis]
  rw [q.1 _ (by simpa using w),Pi.smul_apply,r _ (by simpa using w),smul_zero]

end NR15.Root.Hollow
