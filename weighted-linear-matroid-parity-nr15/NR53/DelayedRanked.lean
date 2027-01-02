import NR53.DelayedSealed
import NR53.ProjectRevised
import NR53.LadderParent

/-! An active physical coordinate lies in a live group. The scan parent also hits the physical passive coordinate, even if the pivot has changed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M : Table F H I} {L : Posted F I} {i j : I} {k l : H} {x : I → F}
namespace Delayed
variable {A : Set I} {T S : Finset U} {μ : H → H} {q : I → F}
variable {σ : I → ℕ} {m n t : ℕ} {y : I → F} {a : H}
variable {P : I → Prop} {N : Table F H I} {G : Posted F I} {τ : I → ℕ}
  {B : Set I}
namespace Closed
variable [Fintype H] (s : Closed E M L σ)

section

include s
open Guide EndTime
variable (g : Guide E) {id : I → ℕ}
include g

theorem living (a : g.active i) : (M (R.ofAxis i)).live := by
  obtain ⟨j,v,t⟩ := g.used_by s.sealed a
  rw [s.inner _ v _ t]
  exact (s.permits _ v).1

theorem physical (a : g.active i) :
    ∃ j, g.point j = g.point i ∧ g.velocity j = 1 ∧ g.vec j = axis F j ∧
      (M (R.ofAxis i)).entry j ≠ 0 := by
  have h := s.living g a
  by_cases e : E.full (R.ofAxis i)
  · have z : M (R.ofAxis (g.point i)) = M (R.ofAxis i) := s.contains h e (g.atPin e)
    have b : E.full (R.ofAxis (g.point i)) := (E.same (s.same z)).mpr e
    have p : g.point (g.point i) = g.point i := g.pin_eq e
    have t : ¬g.active (g.point i) := by rw [active,ite_eq_left b];exact fun q => q p.symm
    have u : ¬E.dark (R.ofAxis (g.point i)) := fun m => E.inactive m b
    refine ⟨g.point i,p,by rw [velocity,ite_eq_right t,ite_eq_right u],g.vector_pin e,?_⟩
    obtain ⟨c,d,r⟩ := s.shade_scale h e
    have q := r (g.point i) (s.same z.symm)
    rw [Frame.at_entry h z] at q
    rw [q]
    exact mul_ne_zero d (g.atPin e)
  · let j := (M (R.ofAxis i)).pin
    have y : ¬(M (R.ofAxis i)).wide := mt (s.large _) e
    have q : R.ofAxis j = R.ofAxis i := s.alone _ y
    have l : ¬g.active j := by
      rw [active,q,ite_eq_right e]
      exact fun b => s.distinct _ h y b.2.symm
    have m : g.velocity j = 1 := by
      rw [velocity,ite_eq_right l,q,ite_eq_right (s.bright _ h)]
    exact ⟨j,congrArg g.pin q,m,g.trivial_vec (by rwa [q]),s.nonzero h⟩

end

/-! A confirmed parent precedes the first trial and all insertions of the destination group, including those attached before its first trial. -/
section

include s
open Guide EndTime
variable (g : Guide E) {id : I → ℕ}
include g

theorem old_first (a : g.active i) (h : L.used j)
    (t : g.point j = g.point i) : (M (R.ofAxis i)).time < σ j := by
  have l : M (R.ofAxis i) = M (R.ofAxis j) :=
    (s.merged_live (s.living g a) (s.permits _ h).1).mpr (g.group.mp t.symm)
  rw [l];exact s.early _ h

theorem first_rank (a : g.active i) :
    (M (R.ofAxis i)).time < g.startRank L σ i := by
  obtain ⟨j,h,t⟩ := g.used_by s.sealed a
  have e := g.same_point s.sealed.toLedger h t
  exact le_csInf (show {k | ∃ j, L.used j ∧ g.point j = g.point i ∧
      (j = i ∨ L.v j i ≠ 0) ∧ σ j = k}.Nonempty
      from ⟨_,j,h,e,.inr t,rfl⟩)
    (by rintro k ⟨l,m,q,_,rfl⟩;exact s.old_first g a m q)

theorem new_first (a : g.active i) (n : ℕ) (id : I → ℕ) :
    (n+1)*(M (R.ofAxis i)).time+n < g.layout L σ n id i := by
  unfold layout revised
  by_cases h : i ∈ g.needed L
  · rw [ite_eq_left h,added]
    have y := Nat.mul_le_mul_left (n+1) (s.first_rank g a)
    rw [Nat.mul_succ] at y
    omega
  have f := (g.normalized_all s.sealed a).resolve_right h
  rw [ite_eq_right h,ite_eq_left f,prior]
  exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (s.old_first g a f rfl) (by omega)) _

theorem earlier_group (a : g.active i) (u : g.active j) (t : g.point j = g.point i)
    (n : ℕ) (id : I → ℕ) :
    (n+1)*(M (R.ofAxis i)).time+n < g.layout L σ n id j := by
  rw [(s.merged_live (s.living g a) (s.living g u)).mpr (g.group.mp t.symm)]
  exact s.new_first g u n id

end

/-! A nonzero contact made by an old direction survives no later than its old slot. An inserted auxiliary axis may become the earlier witness. -/
section

include s
open Guide EndTime
variable (g : Guide E) {id : I → ℕ}
include g

theorem persists (u : ∀ i, id i < n) (h : L.used j) (t : (D.B *ᵥ L.v j) i ≠ 0) :
    ∃ l, g.active l ∧ g.layout L σ n id l ≤ prior σ n j ∧ (D.B *ᵥ g.vec l) i ≠ 0 := by
  obtain ⟨l,c,e,q⟩ := s.sparse _ h
  have v := g.normalize_pair (i:=j) (j:=l) (b:=c) (by rw [← q];exact s.space j h)
  have m : L.v j = g.normalized j - c • g.normalized l := q.trans v
  rw [m,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at t
  by_cases a : (D.B *ᵥ g.normalized j) i = 0
  · rw [a,zero_sub,neg_ne_zero,mul_ne_zero_iff] at t
    have r : g.active l := by
      by_contra f
      exact t.2 (by rw [normalized,ite_eq_right f,mulVec_zero];rfl)
    have w := aux_appears q e t.1
    have d : l ∈ g.needed L := ⟨r,j,h,e,w⟩
    exact ⟨l,r,by rw [layout,revised,ite_eq_left d];exact (g.added_lt u h (g.same_point s.sealed.toLedger h w) (.inr w)).le,
      by simpa only [normalized,ite_eq_left r] using t.2⟩
  have r : g.active j := by
    by_contra f
    exact a (by rw [normalized,ite_eq_right f,mulVec_zero]; rfl)
  refine ⟨j,r,?_,by simpa only [normalized,ite_eq_left r] using a⟩
  unfold layout revised
  split
  · exact (g.added_lt u h rfl (.inl rfl)).le
  rw [ite_eq_left (show j ∈ primary L from h)]

end

/-! P.23.4 in the form needed at the next move. The actual chronological layout of normalized directions itself satisfies the parent hypothesis of the prefix lemma. -/
section

include s
open Guide EndTime
variable (g : Guide E) {id : I → ℕ}
include g

theorem ranked (u : ∀ i, id i < n) : Ranked g (g.layout L σ n id) := by
  intro i a
  obtain ⟨j,y,p,v,h⟩ := s.physical g a
  let m := (n+1)*(M (R.ofAxis i)).time+n+1
  have f (l) (b : g.active l) (e : g.point l = g.point i) : m ≤ g.layout L σ n id l :=
    s.earlier_group g a b e n id
  rcases (s.parent _ (s.living g a)).issued with ⟨_,r⟩|⟨l,t,r,q⟩
  · exact ⟨j,m,_,y,p,f,.inl rfl,by rw [pullRow,v,dot_axis,← r];exact h⟩
  rw [q] at h
  obtain ⟨l',b,c,d⟩ := s.persists g u t h
  have z : g.layout L σ n id l' < m := by
    rw [prior,r] at c
    exact Nat.lt_succ_of_le c
  have o : g.point l' ≠ g.point j := fun e => z.not_ge (f _ b (e.trans y))
  refine ⟨j,m,_,y,p,f,.inr ⟨l',b,z,rfl⟩,?_⟩
  rw [Guide.outside,of_apply,ite_eq_left o,v,D.form.skew,axis_dot]
  exact neg_ne_zero.mpr d

theorem layout_active (u : ∀ i, id i < n) (h : Function.Injective id) :
    Set.InjOn (g.layout L σ n id) {i | g.active i} :=
  (g.layout_inj u h s.unique).mono (fun _ a => g.normalized_all s.sealed a)

end

end Closed
end Delayed

end NR53.Skew.Hubs
