import NR53.PortList

/-! Virtual products and exact tests are interchangeable. No
product uses more than one direction from a part. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I J U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {A : Matrix I I F}

section

def virtuals (R : Hubs D H) (h : H) : Set (Ext F (I → F)) :=
  {x | x = 1 ∨ ∃ i, R.tag i = h ∧ x = bothEnds R i}

variable {S : Set H}

theorem mix_bundle {x : Ext F (I → F)} (a : Mix (virtuals R) S x) :
    ∃ l : List U, l.Nodup ∧ (∀ i ∈ l, R.tag i ∈ S) ∧ x = bundle R l := by
  induction a with
  | empty => exact ⟨[],List.nodup_nil,by simp,rfl⟩
  | @take S h x y v e m ih =>
    obtain ⟨l,n,g,rfl⟩ := ih
    rcases e with rfl|⟨i,rfl,rfl⟩
    · rw [one_mul]; exact ⟨l,n,fun i q => (g i q).1,rfl⟩
    refine ⟨i::l,List.nodup_cons.mpr ⟨fun q => (g i q).2 rfl,n⟩,?_,rfl⟩
    intro j q
    rcases List.mem_cons.mp q with rfl|w
    · exact v
    · exact (g j w).1

theorem bundle_mix {l : List U} (n : l.Nodup) (g : ∀ i ∈ l, R.tag i ∈ S)
    (e : ∀ i ∈ l, ∀ j ∈ l, R.tag i = R.tag j → i = j) :
    Mix (virtuals R) S (bundle R l) := by
  induction l generalizing S with
  | nil => exact .empty _
  | cons i l ih =>
    obtain ⟨u,b⟩ := List.nodup_cons.mp n
    refine .take (g i (by simp)) (Or.inr ⟨i,rfl,rfl⟩) (ih b ?_ ?_)
    · intro j q
      refine ⟨g j (by simp [q]),?_⟩
      intro d
      exact u ((e j (by simp [q]) i (by simp) d) ▸ q)
    · exact fun j a k b => e j (by simp [a]) k (by simp [b])

def readout (_R : Hubs D H) (c : I → F) : Ext F (I → F) →ₗ[F] (I → F) :=
  (response (dotProductEquiv F I c)).comp (matrixForm D.form).C

theorem virtual_query [Fintype U] (R : Hubs D H) (c z : I → F) (S : Set H)
    (P : Finset U) (m : ∀ i, i ∈ P ↔ R.tag i ∈ S) :
    (∃ T ⊆ P, (R.inputRow c).success z T) ↔
      ∃ x, Mix (virtuals R) S x ∧ z ⬝ᵥ readout R c x ≠ 0 := by
  classical
  constructor
  · rintro ⟨T,q,a⟩
    have n := T.nodup_toList
    refine ⟨_,bundle_mix n (fun i h => (m i).mp (q (mem_toList.mp h))) ?_,
      (bundle_test R c z n (fun _ => mem_toList)).mpr a⟩
    intro i u j v e
    have b := Hubs.distinct_tag a.inj
    exact congrArg Subtype.val (@b ⟨i,mem_toList.mp u⟩ ⟨j,mem_toList.mp v⟩ e)
  · rintro ⟨x,q,u⟩
    obtain ⟨l,n,g,rfl⟩ := mix_bundle q
    exact ⟨l.toFinset,fun i h => (m i).mpr (g i (List.mem_toFinset.mp h)),
      (bundle_test R c z n (fun _ => List.mem_toFinset.symm)).mp u⟩

end

/-! The local space in the shared-pivot theorem is exactly the
linear span of the actual two-coordinate responses. -/
theorem dot_span (x : I → F) (U : Set (I → F)) :
    x ∈ Submodule.span F U ↔ ∀ z, (∀ u ∈ U, z ⬝ᵥ u = 0) → z ⬝ᵥ x = 0 := by
  constructor
  · intro a z e
    have m : Submodule.span F U ≤ LinearMap.ker (dotProductEquiv F I z) :=
      Submodule.span_le.mpr (fun {u} h => LinearMap.mem_ker.mpr (e u h))
    exact LinearMap.mem_ker.mp (m a)
  · intro a
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := Submodule.span F U),
      Submodule.mem_dualCoannihilator]
    intro f g
    obtain ⟨z,rfl⟩ := (dotProductEquiv F I).surjective f
    exact a z (fun u e => (Submodule.mem_dualAnnihilator _).mp g _ (Submodule.subset_span e))

theorem virtual_span [Fintype U] (R : Hubs D H) (c : I → F) (S : Set H)
    (P : Finset U) (m : ∀ i, i ∈ P ↔ R.tag i ∈ S) :
    Submodule.map (readout R c) (blends F (virtuals R) S) = R.W P c := by
  rw [blends,Submodule.map_span]
  ext x
  rw [dot_span]
  change _ ↔ ∀ z, R.Blocks P c z → z ⬝ᵥ x = 0
  refine forall_congr' fun z => imp_congr_left ?_
  have y := not_congr (virtual_query R c z S P m)
  simp only [not_exists,not_and,not_not] at y
  rw [Hubs.Blocks,y]
  constructor
  · intro e x u; exact e _ ⟨x,u,rfl⟩
  · rintro a _ ⟨v,b,rfl⟩; exact a _ b

theorem local_span [Fintype U] (E : R.Resolution) {k : H} (b : E.full k)
    (A : H → Set (Ext F (I → F)))
    (m : ∀ h, E.together k h → Submodule.span F (A h) = Submodule.span F (virtuals R h))
    (x : I → F) :
    x ∈ Submodule.map (readout R (E.row k)) (blends F A {h | E.together k h}) ↔
      (∀ i, ¬E.together k (R.ofAxis i) → x i = 0) ∧ E.row k ⬝ᵥ x = 0 := by
  classical
  rw [swap_parts (S := {h | E.together k h}) m,virtual_span _ _ _ (univ.filter (fun i => E.together k (R.tag i)))
    (fun _ => by simp),E.inside b]

end NR53.Wedge
