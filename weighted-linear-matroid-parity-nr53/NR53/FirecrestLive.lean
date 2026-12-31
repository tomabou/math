import NR53.FirecrestOwners
import NR53.Leaf
import NR53.RatioPhysical

/-! A realized direction lies in its child's virtual span. A zero direction costs no child in the expansion, since it contributes only a scalar. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Force
open Matrix Finset Skew Skew.Hubs Wedge Cofactor
variable {F U G V : Type} [Field F] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D G} {d z : Fin n → F} {T : Finset U}
  {g : V → F} {m : V × Bool → Fin n → F} {k : V → G} {S : Set G}

theorem star_in (u : ∀ i, m (i,false) = axis F (R.hub (k i)))
    (v : ∀ i j, m (i,true) j ≠ 0 → R.ofAxis j = k i) (i : V) :
    Cofactor.pair g m i ∈ Submodule.span F (virtuals R (k i)) := by
  rw [leaves_set,Cofactor.pair,u]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (.inl rfl : (1 : Ext F (Fin n → F)) ∈
      stars F (R.hub (k i)) {j | R.ofAxis j = k i}))
  exact in_stars _ _ _ (fun j h => by by_contra p; exact h (v i j p))

theorem star_product (u : ∀ i, m (i,false) = axis F (R.hub (k i)))
    (v : ∀ i j, m (i,true) j ≠ 0 → R.ofAxis j = k i) (l : List V)
    (a : Function.Injective k) (e : l.Nodup)
    (r : ∀ i ∈ l, m (i,true) ≠ 0 → k i ∈ S) :
    Cofactor.product g m l ∈ blends F (virtuals R) S := by
  induction l generalizing S with
  | nil => exact (Mix.empty _).member
  | cons i l ih =>
    rw [Cofactor.product]
    obtain ⟨b,c⟩ := List.nodup_cons.mp e
    by_cases h : m (i,true) = 0
    · rw [Cofactor.pair,h,map_zero,mul_zero,add_zero,smul_mul_assoc,one_mul]
      exact Submodule.smul_mem _ _ (ih c fun j s => r j (.tail _ s))
    refine mul_blends (r i (.head _) h) (star_in u v i) (ih c ?_)
    intro j p w
    refine ⟨r j (.tail _ p) w,fun y => ?_⟩
    exact b ((a y) ▸ p)

/-! Expand the physical cofactor test as a successful virtual choice using only groups with a nonzero direction. -/
section
variable [Fintype V] [DecidableEq V] [Fintype U]

theorem star_test (u : ∀ i, m (i,false) = axis F (R.hub (k i)))
    (v : ∀ i j, m (i,true) j ≠ 0 → R.ofAxis j = k i) (a : Function.Injective k)
    (r : ∀ i, m (i,true) ≠ 0 → k i ∈ S)
    (t : Test (merged (matrixForm D.form) g m) (project m d) (project m z) 0) :
    ∃ Y, Wedge.confined R S Y ∧ (R.inputRow d).success z Y := by
  classical
  let l := (univ : Finset V).toList
  let x := Cofactor.product g m l
  have p := (Cofactor.physical (matrixForm D.form) g m (l:=l) univ.nodup_toList
    (by simp [l]) d z t).1
  rw [Cofactor.read,dot_cons,zero_mul,zero_add] at p
  let L := (dotProductEquiv F (Fin n) z).comp (readout R d)
  have q : L x ≠ 0 := p
  obtain ⟨y,s,w⟩ := Wedge.realizes (star_product u v l a univ.nodup_toList
    (fun i _ => r i)) q
  obtain ⟨Y,b,h⟩ := (virtual_query R d z S (univ.filter (fun i => R.tag i ∈ S))
    (by simp)).mpr ⟨y,s,w⟩
  exact ⟨Y,fun i j => (mem_filter.mp (b j)).2,h⟩

end

/-! W.9. No selected part can have a zero physical direction after any successful sequence of substitutions, including the empty-first test. -/
section
variable [Fintype U] [DecidableEq U]

set_option maxHeartbeats 600000 in
theorem Indispensable.live
    (l : Indispensable (R.inputRow d) z T) (e : (R.inputRow d).success z T)
    {g : ↥T → F} {m : ↥T × Bool → Fin n → F}
    (u : ∀ i, m (i,false) = axis F (R.hub (R.tag i)))
    (v : ∀ i j, m (i,true) j ≠ 0 → R.ofAxis j = R.tag i)
    (t : Test (merged (matrixForm D.form) g m) (project m d) (project m z) 0) :
    ∀ i, m (i,true) ≠ 0 := by
  classical
  let S := {h | ∃ i : ↥T, m (i,true) ≠ 0 ∧ R.tag i.val = h}
  have a : Function.Injective (fun i : ↥T => R.tag i.val) :=
    Hubs.distinct_tag e.inj
  obtain ⟨Y,b,h⟩ := star_test (S:=S) (k:=fun i : ↥T => R.tag i.val) u v a
    (fun i q => ⟨i,q,rfl⟩) t
  have s : S ⊆ occupied (R.inputRow d) T := by
    rintro _ ⟨i,_,rfl⟩
    exact ⟨_,i.property,rfl⟩
  have all := l.all s b h
  intro i
  have r : R.tag i.val ∈ occupied (R.inputRow d) T := ⟨_,i.property,rfl⟩
  rw [all] at r
  obtain ⟨j,w,eq⟩ := r
  exact a eq ▸ w

end

end NR53.Force
