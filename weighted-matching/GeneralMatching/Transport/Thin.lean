import GeneralMatching.Transport.Reweight

/-!
付録 A.3. WM.BinaryNear の分離テストと成分併合を、単位供給の
仮定を外して用いる。テストの間で同じフローを選ぶ必要はない。
-/
namespace GM.Trans
open WM WM.Root WM.BinaryNear
open WM.Flow (Changes)
open Finset
noncomputable section

variable {U L q : ℕ} {d : Changes} {l : ListE} {z : Split} {t : Near.Plan}

def pass (t : Near.Plan) (L q : ℕ) (d : Changes) (z : Split) :=
  (tests (BinaryNear.bound L)).foldl (check t L q d) z

def roundStep (t : Near.Plan) (L q : ℕ) (d : Changes) (z : Split) :=
  merge (L+1) (pass t L q d z)

def thin (t : Near.Plan) (L q : ℕ) (d : Changes) (l : ListE) :=
  all ((roundStep t L q d)^[BinaryNear.fuel L] ([],l))

theorem many_checks (good : Near.Good t L) (h : Data L q U d (all z)) (ts : List Trial) :
    let y := ts.foldl (check t L q d) z
    Data L q U d (all y) ∧ Refines y z ∧ y.2.length ≤ z.2.length ∧
      ∀ u ∈ ts, Witness q u y := by
  induction ts generalizing z with
  | nil => exact ⟨h,⟨List.Subset.refl _, List.Subset.refl _⟩,le_rfl,by simp⟩
  | cons u ts ih =>
    obtain ⟨hg,hw,_⟩ := h.checked good u
    obtain ⟨ok,sub,len,wit⟩ := ih hg
    have this_sub : Refines (check t L q d z u) z := retained_refines .. 
    have shrink : (check t L q d z u).2.length ≤ z.2.length := List.filter_sublist.length_le
    refine ⟨ok,sub.trans this_sub,len.trans shrink,fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl|hi
    · exact hw.refine sub
    · exact wit _ hi

theorem Data.separates (h : Data L q U d (all z)) {s : ℕ → ℕ}
    (contract : Represents s z.1) (all_tests : ∀ u ∈ tests (BinaryNear.bound L), Witness q u z) :
    (contracted s).Separates z.2.toFinset (depth L) := by
  intro S hs small i hi
  have outside (e) (he : e ∈ S) := List.mem_toFinset.mp (hs he)
  have inside (e) (he : e ∈ S) : e ∈ all z := List.mem_append.mpr (.inr (outside e he))
  have unique : Set.InjOn (address q) S :=
    fun _ ha _ hb => List.inj_on_of_nodup_map h.simple (inside _ ha) (inside _ hb)
  obtain ⟨u,hu,hit,miss⟩ := single (fun j hj => h.key (inside j hj)) unique small hi
  obtain ⟨p,zero,paint⟩ := all_tests u hu
  refine ⟨p,?_,?_⟩
  · change p (s (front i)) ≠ p (s (back i))
    rw [contract p zero,contract p zero]
    have val := paint i (outside i hi)
    rw [gap,color,if_pos hit] at val
    exact fun he => one_ne_zero (val.symm.trans (sub_eq_zero.mpr he))
  · intro j hj ne
    change p (s (front j)) = p (s (back j))
    rw [contract p zero,contract p zero]
    have val := paint j (outside j hj)
    rw [gap,color,if_neg (by rw [miss j hj ne]; decide)] at val
    exact sub_eq_zero.mp val

theorem Data.regroup (h : Data L q U d (all z)) (free : Free z.1)
    (all_tests : ∀ u ∈ tests (BinaryNear.bound L), Witness q u z) :
    let y := merge (L+1) z
    (all z).Perm (all y) ∧ Free y.1 ∧ 4*y.2.length ≤ 3*z.2.length := by
  let n := L+1
  have old : Inside n z.1 := fun _ he => h.inside _ (List.mem_append.mpr (.inl he))
  have fresh : Inside n z.2 := fun _ he => h.inside _ (List.mem_append.mpr (.inr he))
  obtain ⟨s,dsu,flat,rep⟩ := build old
  let g := contracted s
  let E := z.2.toFinset
  have few : g.vertices E ⊆ range (2^n) := by
    intro v hv
    rcases mem_union.mp hv with ha|hb
    · obtain ⟨e,he,rfl⟩ := mem_image.mp ha
      exact mem_range.mpr (dsu.find (fresh e (List.mem_toFinset.mp he)).1).2.valid
    · obtain ⟨e,he,rfl⟩ := mem_image.mp hb
      exact mem_range.mpr (dsu.find (fresh e (List.mem_toFinset.mp he)).2).2.valid
  have sz : (g.vertices E).card < 2^depth L :=
    lt_of_le_of_lt ((card_le_card few).trans (card_range _).le)
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have sep := h.separates rep all_tests
  have sparse : E.card ≤ 2*(g.vertices E).card := sep.sparse sz
  have diff : ∀ e ∈ z.2, s (front e) ≠ s (back e) := by
    intro e he
    obtain ⟨p,hp,_⟩ := sep {e} (singleton_subset_iff.mpr (List.mem_toFinset.mpr he))
      (by rw [card_singleton]; unfold depth; omega) e (mem_singleton_self _)
    exact fun eq => hp (congrArg p eq)
  let u : Acc := (start n z.1,z.1,[])
  have pre : Prefix n s u := ⟨dsu,free,by simpa [all,u]⟩
  obtain ⟨r,A,done⟩ := many pre fresh
  let y := merge n z
  have perm : (all z).Perm (all y) := by
    have hh := done.perm
    change ((z.1 ++ []) ++ z.2).Perm (all y) at hh
    rw [List.append_nil] at hh
    exact hh
  have flat' : Flat r z.2 :=
    fun i hi => done.finish.flat i (perm.subset (List.mem_append.mpr (.inr hi)))
  have size := card_le_card (touched done.keep flat' diff)
  have num : E.card = z.2.length :=
    List.toFinset_card_of_nodup (List.Nodup.of_append_right (h.numbered.of_map _))
  have sum : A.card + 2*z.1.length ≤ 2*y.1.length := done.count
  have same : z.1.length+z.2.length = y.1.length+y.2.length := by
    simpa [all] using perm.length_eq
  refine ⟨perm,done.finish.free,?_⟩
  change 4*y.2.length ≤ 3*z.2.length
  change (g.vertices E).card ≤ A.card at size
  omega

theorem round_spec (good : Near.Good t L) (h : Data L q U d (all z)) (hf : Free z.1) :
    let y := roundStep t L q d z
    Data L q U d (all y) ∧ Free y.1 ∧ all y ⊆ all z ∧ 4*y.2.length ≤ 3*z.2.length := by
  obtain ⟨hg,sub,len,wit⟩ := many_checks good h (tests (BinaryNear.bound L))
  obtain ⟨hp,free,shrink⟩ := hg.regroup (hf.sub sub.1) wit
  exact ⟨hg.perm hp,free,hp.symm.subset.trans sub.total,shrink.trans (Nat.mul_le_mul_left _ len)⟩

theorem rounds_spec (good : Near.Good t L) (h : Data L q U d (all z)) (hf : Free z.1) (k : ℕ) :
    let y := (roundStep t L q d)^[3*k] z
    Data L q U d (all y) ∧ Free y.1 ∧ all y ⊆ all z ∧ 2^k*y.2.length ≤ z.2.length := by
  induction k generalizing z with
  | zero => simpa using And.intro h (And.intro hf (List.Subset.refl (all z)))
  | succ k ih =>
    rw [Nat.mul_succ,Function.iterate_add_apply]
    obtain ⟨h₁,f₁,s₁,l₁⟩ := round_spec good h hf
    obtain ⟨h₂,f₂,s₂,l₂⟩ := round_spec good h₁ f₁
    obtain ⟨h₃,f₃,s₃,l₃⟩ := round_spec good h₂ f₂
    obtain ⟨h₄,f₄,s₄,l₄⟩ := ih h₃ f₃
    let step := roundStep t L q d
    have hh : 2*(step (step (step z))).2.length ≤ z.2.length := by unfold step; omega
    refine ⟨h₄,f₄,s₄.trans (s₃.trans (s₂.trans s₁)),?_⟩
    rw [pow_succ',Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 2 l₄).trans hh

theorem thin_spec (good : Near.Good t L) (h : Data L q U d l) :
    Data L q U d (thin t L q d l) ∧ Free (thin t L q d l) ∧ thin t L q d l ⊆ l := by
  let z : Split := ([],l)
  let y := (roundStep t L q d)^[BinaryNear.fuel L] z
  obtain ⟨hg,hf,hs,hk⟩ := rounds_spec good (z:=z) h Free.empty (L+1)
  have empty : y.2=[] := by
    by_contra ne
    have ge : 2^(L+1) ≤ 2^(L+1)*y.2.length :=
      Nat.le_mul_of_pos_right _ (List.length_pos_of_ne_nil ne)
    exact (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self L)).not_ge
      (ge.trans (hk.trans h.length))
  refine ⟨hg,?_,hs⟩
  change Free (y.1 ++ y.2)
  rw [empty,List.append_nil]
  exact hf

end
end GM.Trans
