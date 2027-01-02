import NR15.Root.HollowFacing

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

variable {E : J → Finset I} {s : J → I → F}

variable {j l : J}


theorem Window.pull (w : Window K U E s j) (c : Screen K Q B S E s u v H)
    (m : T ⊆ U) (h : Rad K (E j ∪ T) z) (q : s j ⬝ᵥ z = 0)
    (x : I → F) (e : Unseen T (K *ᵥ v j) x)
    (g : Shift K Q B S x a) : link K (x+a) z = 0 := by
  obtain ⟨p,r,t,d⟩ := w.correction c (x:=x) ⟨e.1.mono m,e.2⟩
  have u₀ := g.paid.add (r.mono (c.rooms.inside j))
  have z₀ := c.shifted g (r.mono (c.rooms.inside j)) d
  have v₀ : Unseen (E j ∪ U) (s j) z :=
    ⟨h.1.mono (union_subset_union_right m),q⟩
  have y : link K (a+p) z = 0 := by
    rw [link,c.step.prior.skew,← link,w.focus c.rooms u₀ z₀ v₀,link,
      h.ann c.step.prior ((trim_on _ _).mono subset_union_left),neg_zero]
  rw [show x+a=(x-p)+(a+p) by abel,link,add_dotProduct,
    h.dot ((e.1.mono subset_union_right).sub (r.mono subset_union_left)),← link,y,add_zero]

theorem Window.annihilate (w : Window K U E s j) (c : Screen K Q B S E s u v H)
    (m : T ⊆ U) (l : U ⊆ S) (h : Rad K (E j ∪ T) (x+y)) (q : s j ⬝ᵥ (x+y) = 0)
    (t : On (E j) x) (n : On T y)
    (b : Flat B T) (v₀ : Hit B T (K *ᵥ v j) g) (a : g ⬝ᵥ y = 0) : x+y = 0 := by
  obtain ⟨p,r,ν⟩ := v₀.swap.ray b
  have k : K *ᵥ v j ⬝ᵥ y = 0 := by
    have z := h.ann c.step.prior ((c.ray j).rad.1.mono subset_union_left)
    rw [add_dotProduct,(c.ray j).rad.dot t,zero_add,dotProduct_comm] at z
    exact z
  have e : Rad B T y := by
    refine rad_of_unseen c.step.post n (fun u q₀ => ?_) r.rad ν
    obtain ⟨u₀,u₁⟩ := c.step.lift (q₀.1.mono (m.trans l))
    rw [← u₁.both (n.mono (m.trans l)) (t.mono (c.rooms.inside j)),add_comm y x]
    exact w.pull c m h q u q₀ u₁
  obtain rfl : y = 0 := v₀ _ e k a
  rw [add_zero] at h q ⊢
  obtain ⟨d,rfl⟩ := (c.ray j).gen x ⟨t,fun _ u => h.2 _ (mem_union_left _ u)⟩ q
  have z := h.dot (r.rad.1.mono subset_union_right)
  rw [mulVec_smul,dotProduct_smul,smul_eq_mul,dotProduct_comm] at z
  rw [(mul_eq_zero.mp z).resolve_right ν,zero_smul]

end NR15.Root.Hollow
