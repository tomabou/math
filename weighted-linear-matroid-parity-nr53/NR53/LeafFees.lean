import NR53.ClockCost

/-! Fees of initial stars are exactly the sums of the charges of
the selected names. A successful test rules out repeated hubs. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ} {x y : Ext F (I → F)}
  {w b : ℤ} {j : I} {L : Set I} {k : H}
variable [Fintype U] {S : Set H} {z : I → F}

omit [Fintype U] in
theorem leaf_join (m : Join (leaves R p s) S w b x y) :
    ∃ l : List U, l.Nodup ∧ (∀ i ∈ l, R.tag i ∈ S) ∧
      x = bundle R l ∧ w = ∑ i ∈ l.toFinset, pairPrice R p i := by
  induction m with
  | empty => exact ⟨[],List.nodup_nil,by simp,rfl,by simp⟩
  | @take S k w b v d x y z t a q _ ih =>
    obtain ⟨l,n,u,rfl,rfl⟩ := ih
    rcases q with ⟨rfl,_,rfl,_⟩|⟨i,h,c,rfl,_,rfl,_⟩
    · rw [one_mul,zero_add]
      exact ⟨l,n,fun i e => (u i e).1,rfl,rfl⟩
    change R.ofAxis i = k at h
    subst k
    obtain ⟨j,rfl⟩ := (R.cover i).resolve_left c
    have e : j ∉ l := fun m => (u j m).2 rfl
    refine ⟨j::l,List.nodup_cons.mpr ⟨e,n⟩,?_,rfl,?_⟩
    · intro i v
      rcases List.mem_cons.mp v with rfl|m
      · exact a
      · exact (u i m).1
    · rw [List.toFinset_cons,sum_insert (by simpa using e)]
      rfl

omit [Fintype U] in
theorem from_list {l : List U} (n : l.Nodup) (g : ∀ i ∈ l, R.tag i ∈ S)
    (e : ∀ i ∈ l, ∀ j ∈ l, R.tag i = R.tag j → i = j) :
    Raw (Join (leaves R p s) S) (∑ i ∈ l.toFinset, pairPrice R p i) (bundle R l) := by
  induction l generalizing S with
  | nil => rw [List.toFinset_nil,sum_empty]; exact ⟨_,_,.empty _⟩
  | cons i l ih =>
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    obtain ⟨b,y,t⟩ := ih (S := S \ {R.tag i}) v
      (fun j a => ⟨g j (by simp [a]),fun c => u
        ((e j (by simp [a]) i (by simp) c) ▸ a)⟩)
      (fun j a k b => e j (by simp [a]) k (by simp [b]))
    rw [List.toFinset_cons,sum_insert (by simpa using u),bundle]
    exact ⟨_,_,.take (g i (by simp)) (Or.inr ⟨R.tip i,rfl,R.diff i,rfl,rfl,rfl,rfl⟩) t⟩

omit [Fintype U] in
theorem leaf_fees (R : Hubs D H) (p s : I → ℤ) (z : I → F) (w : ℤ) :
    Costs (Join (leaves R p s) Set.univ) (matrixForm D.form) D.c z w ↔
      ∃ T, R.success z T ∧ ∑ i ∈ T, pairPrice R p i = w := by
  constructor
  · rintro ⟨_,_,_,v,t⟩
    obtain ⟨l,n,_,rfl,rfl⟩ := leaf_join v
    exact ⟨l.toFinset,(bundle_test R D.c z n (fun _ => List.mem_toFinset.symm)).mp t,rfl⟩
  · rintro ⟨T,v,rfl⟩
    have q : ∀ i ∈ T.toList, ∀ j ∈ T.toList, R.tag i = R.tag j → i = j := by
      intro i a j b h
      have e := Hubs.distinct_tag v.inj
      exact congrArg Subtype.val (@e ⟨i,mem_toList.mp a⟩ ⟨j,mem_toList.mp b⟩ h)
    have a := from_list (S := Set.univ) (p := p) (s := s) T.nodup_toList
      (fun _ _ => Set.mem_univ _) q
    rw [toList_toFinset] at a
    obtain ⟨_,_,m⟩ := a
    exact ⟨_,_,_,m,(read_bundle R z T).mpr v⟩

end NR53.Wedge
