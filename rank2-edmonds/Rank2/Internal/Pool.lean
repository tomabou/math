import Rank2.Internal.Kin

/-! Representatives inside a proper clan give exactly the same
blocks outside. A discrepancy would enlarge the maximal clan by
all classes where that discrepancy occurs in one fixed color. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K}
    {V S T : Set (Fin m)} {i j k p x y z : Fin m} {u : Bool}

def pool (W : Cells m K) (V : Set (Fin m)) (x : Fin m) := {y | Kin W V x y}

theorem BothColors.clan (h : BothColors W V) (hi : i ∈ V) : Clan W V (pool W V i) := by
  have all (S : Set (Fin m)) (hs : S ⊆ pool W V i) :
      ∃ T, Clan W V T ∧ i ∈ T ∧ S ⊆ T := by
    induction S, Set.toFinite S using Set.Finite.induction_on with
    | empty =>
      obtain ⟨T,ht,hi',_⟩ := kin_refl W h.size hi
      exact ⟨T,ht,hi',Set.empty_subset T⟩
    | @insert x S hx _ ih =>
      obtain ⟨T,ht,hi',hh⟩ := ih (fun _ he => hs (.inr he))
      obtain ⟨U,hu,hi'',hx'⟩ := hs (.inl rfl)
      exact ⟨T ∪ U,ht.union hu h hi' hi'',.inl hi',
        Set.insert_subset (.inr hx') (Set.Subset.trans hh Set.subset_union_left)⟩
  obtain ⟨T,ht,hi',hh⟩ := all _ Set.Subset.rfl
  have hh' : pool W V i = T :=
    Set.Subset.antisymm hh (fun _ he => ⟨_,ht,hi',he⟩)
  rwa [hh']

theorem BothColors.beyond (h : BothColors W V) (hi : i ∈ V) (u : Bool) :
    ∃ j ∈ V, ¬Kin W V i j ∧ Color W u i j := by
  have hg := h.clan hi
  obtain ⟨x,hx,y,hy,he⟩ := (h.spans u).edge hg.sub ⟨i,kin_refl W h.size hi⟩ hg.proper
  have hh : Kin W V i x := hx
  exact ⟨y,hy.1,hy.2,hh.symm.other h hy.1 (fun he' => hy.2 (hh.trans h he')) he⟩

theorem BothColors.same_red (h : BothColors W V) (hi : i ∈ V) (hj : j ∈ V) (hp : p ∈ V)
    (he : Color W u i p) (hf : Color W u j p) :
    Color W true i p ↔ Color W true j p := by
  cases u
  · exact iff_of_false (he.excludes (h.proper _ hi _ hp)) (hf.excludes (h.proper _ hj _ hp))
  · exact iff_of_true he hf

theorem Kin.test (hi : Kin W V i j) (h : BothColors W V) (hy : y ∈ V) (hz : z ∈ V)
    (hiy : ¬ Kin W V i y) (hiz : ¬ Kin W V i z) (hyz : ¬ Kin W V y z)
    (hc : Color W u i y) (hd : ¬Identical W i j y)
    (he : Color W u i z → Identical W i j z) :
    Color W true y z ↔ Color W true i z := by
  have hc' := hi.other h hy hiy hc
  by_cases hx : Color W u i z
  · apply h.same_red hy hi.left hz _ hx
    by_contra hn
    have hf := h.cross hy hz hyz hn
    have hg := h.forced hy hz hi.left hf (by simpa using hc.rev) (by simpa using hx.rev)
    have hg' := h.forced hy hz hi.right hf (by simpa using hc'.rev)
      (by simpa using (hi.other h hz hiz hx).rev)
    exact hd ⟨hg.2.trans ((he hx).1.trans hg'.2.symm),hg.1.trans ((he hx).2.trans hg'.1.symm)⟩
  · have hf := h.cross hi.left hz hiz hx
    apply h.same_red hy hi.left hz _ hf
    by_contra hn
    have hg : Color W u z y := by simpa using (h.cross hy hz hyz hn).rev
    have hj := hi.other h hz hiz hf
    have hi' := h.forced hi.left hz hy hf (by simpa using hc) (by simpa using hg)
    have hj' := h.forced hi.right hz hy hj (by simpa using hc') (by simpa using hg)
    exact hd (hi'.trans hj'.symm)

theorem Kin.fixed (hij : Kin W V i j) (h : BothColors W V) (hp : p ∈ V)
    (hn : ¬Kin W V i p) (hc : Color W u i p) : Identical W i j p := by
  by_contra he
  let D := {y | y ∈ V ∧ ¬Kin W V i y ∧ Color W u i y ∧ ¬Identical W i j y}
  let S := {x | Kin W V i x ∨ ∃ y ∈ D, Kin W V y x}
  have hs : S ⊆ V := by
    rintro _ (hh|⟨_,_,hh⟩) <;> exact hh.right
  have ht : S ≠ V := by
    intro hg
    obtain ⟨z,hz,hiz,hc'⟩ := h.beyond hij.left (!u)
    obtain ⟨y,hy,hy'⟩ := (show z ∈ S by rwa [hg]).resolve_left hiz
    exact (hy'.other h hij.left (fun hh => hy.2.1 hh.symm) hy.2.2.1.rev).rev.excludes
      (h.proper _ hij.left _ hz) hc'
  have ha : Same (Color W true) V S := by
    intro x hx y hy z hz
    have hiz : ¬ Kin W V i z := fun hg => hz.2 (.inl hg)
    have test (a) (ha : a ∈ S) : Color W true a z ↔ Color W true i z := by
      rcases ha with hk|⟨b,hb,hk⟩
      · exact (hk.red hz.1 hiz).symm
      have hbz : ¬Kin W V b z := fun hg => hz.2 (.inr ⟨b,hb,hg⟩)
      rw [← hk.red hz.1 hbz]
      refine hij.test h hb.1 hz.1 hb.2.1 hiz hbz hb.2.2.1 hb.2.2.2 ?_
      intro hc''
      by_contra hd
      exact hz.2 (.inr ⟨z,⟨hz.1,hiz,hc'',hd⟩,kin_refl W h.size hz.1⟩)
    exact ((test x hx).trans (test y hy).symm).mp
  exact hn ⟨S,⟨hs,ht,ha⟩,.inl (kin_refl W h.size hij.left),
    .inr ⟨p,⟨hp,hn,hc,he⟩,kin_refl W h.size hp⟩⟩

theorem Kin.uniform (hij : Kin W V i j) (h : BothColors W V) (hp : p ∈ V)
    (hn : ¬Kin W V i p) : Identical W i j p := by
  by_cases hx : Color W true i p
  · exact hij.fixed h hp hn hx
  · exact hij.fixed h hp hn (h.cross hij.left hp hn hx)

theorem BothColors.uniform (h : BothColors W V) (_hi : i ∈ V) :
    Uniform W (pool W V i) V := by
  intro x hx y hy z hz
  have a : Kin W V i x := hx
  have b : Kin W V i y := hy
  exact (a.symm.trans h b).uniform h hz.1 (fun e => hz.2 (a.trans h e))

end Rank2.Internal.Star
