import Rank2.Internal.NajiOrtho
/-! Two failures of vertex deletion force a split with a two-vertex side.
We use binary vectors of length three, avoiding the general theory of
isotropic systems. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open Set
variable {V : Type} {E : V → V → Prop} {v : V} {S T R U : Set V}

structure Split (E : V → V → Prop) (v : V) (S T : Set V) : Prop where
  left : 2 ≤ S.ncard
  right : 2 ≤ T.ncard
  leftOut : v ∉ S
  rightOut : v ∉ T
  separate : Disjoint S T
  exhaust : ∀ i, i ≠ v → i ∈ S ∨ i ∈ T
  rect : Rectangle E S T

theorem Split.rev (s : Split E v S T) (p : Prime E) : Split E v T S :=
  ⟨s.right,s.left,s.rightOut,s.leftOut,s.separate.symm,
    fun i h => (s.exhaust i h).symm,s.rect.transpose p.swap⟩

theorem Split.only (s : Split E v S T) {i : V} (hi : i ∈ S) : i ≠ v ∧ i ∉ T :=
  ⟨fun e => s.leftOut (e ▸ hi),disjoint_left.mp s.separate hi⟩

theorem Split.cover (s : Split E v S T) {i : V} (hi : i ∈ Sᶜ) : i = v ∨ i ∈ T :=
  or_iff_not_imp_left.mpr fun ev => (s.exhaust i ev).resolve_left hi

theorem Split.lift (p : Prime E) (hm : 6 ≤ Nat.card V) (v : V)
    (q : ¬Prime (drop E v)) : ∃ S T, Split E v S T := by
  have := p.finite
  have h : ∃ S : Set (Rest v), Rectangle (drop E v) S Sᶜ ∧
      ¬(S.Subsingleton ∨ Sᶜ.Subsingleton) := by
    by_contra! h
    exact q ⟨fun e => p.symm e, fun i => p.irref i,by have := card_rest v; omega,h⟩
  obtain ⟨A,r,hn⟩ := h
  let f : Rest v → V := Subtype.val
  have lift (B : Set (Rest v)) (hb : ¬B.Subsingleton) : 2 ≤ (f '' B).ncard := by
    rw [ncard_image_of_injective B (show Function.Injective f from Subtype.val_injective)]
    have := mt ncard_le_one_iff_subsingleton.mp hb
    omega
  obtain ⟨hs,ht⟩ := not_or.mp hn
  refine ⟨f '' A,f '' Aᶜ,lift A hs,lift Aᶜ ht,?_,?_,?_,?_,?_⟩
  · rintro ⟨x,-,e⟩
    exact x.2 e
  · rintro ⟨x,-,e⟩
    exact x.2 e
  · rw [disjoint_left]
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact hy (Subtype.ext e ▸ hx)
  · intro i hi
    rcases em (⟨i,hi⟩ ∈ A) with h|h
    · left; exact ⟨⟨i,hi⟩,h,rfl⟩
    · right; exact ⟨⟨i,hi⟩,h,rfl⟩
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩ e _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact r i hi j hj e x hx y hy

def signature (x u : V → Prop) (E : V → V → Prop) (v i : V) : Triple :=
  (x i,u i,E v i)

theorem Prime.dimension (p : Prime E) (s : Split E v S T) (r : Split (Naji.flip E v) v R U)
    {x y u z : V → Prop}
    (a : ∀ i ∈ S, ∀ j ∈ T, E i j ↔ x i ∧ y j)
    (b : ∀ i ∈ R, ∀ j ∈ U, Naji.flip E v i j ↔ u i ∧ z j)
    (h : 2 ≤ (S ∩ R).ncard) :
    ∃ i ∈ S ∩ R, ∃ j ∈ S ∩ R,
      signature x u E v i ≠ (False,False,False) ∧
      signature x u E v j ≠ (False,False,False) ∧
      signature x u E v i ≠ signature x u E v j := by
  classical
  have := p.finite
  have hn : (S ∩ R).ncard + 2 ≤ Nat.card V := by
    have l := ncard_le_ncard (show S ∩ R ⊆ S from inter_subset_left)
    have k := ncard_le_ncard (show T ⊆ Sᶜ from fun _ hj hi => disjoint_left.mp s.separate hi hj)
    have := ncard_compl_add_ncard S
    have := s.right
    omega
  have decomp (i : V) (hi : i ∈ S ∩ R) (j : V) (hj : j ∈ (S ∩ R)ᶜ) :
      (E i j ↔ if j = v then E v i else if j ∈ T then x i ∧ y j
       else ¬((u i ∧ z j) ↔ (E v i ∧ E v j))) := by
    classical
    split
    · subst j; exact p.swap i v
    split
    · exact a i hi.1 j (by assumption)
    have hju : j ∈ U := (r.exhaust j (by assumption)).resolve_left fun hjr =>
      hj ⟨(s.exhaust j (by assumption)).resolve_right (by assumption),hjr⟩
    have hf := b i hi.2 j hju
    have hne : i ≠ j := fun e => hj (e ▸ hi)
    rw [Naji.flip] at hf
    tauto
  by_contra! hno
  apply p.no_split h hn
  intro i hi j hj e k hk l hl
  have nz (i : V) (hi : i ∈ S ∩ R) (j : V) (hj : j ∈ (S ∩ R)ᶜ) (e : E i j) :
      signature x u E v i ≠ (False,False,False) := by
    intro hn
    simp only [signature,Prod.mk.injEq,eq_iff_iff,iff_false] at hn
    rw [decomp i hi j hj] at e
    simp [hn.1,hn.2.1,hn.2.2] at e
  have same (x' : V) (hx' : x' ∈ (S ∩ R)ᶜ)
      (hn : signature x u E v k ≠ (False,False,False)) :
      (E k x' ↔ E i x') := by
    have he := hno i hi k hk (nz i hi j hj e) hn
    simp only [signature,Prod.mk.injEq] at he
    rw [decomp k hk x' hx',decomp i hi x' hx',he.1,he.2.1,he.2.2]
  exact ⟨fun f => ⟨(same j hj (nz k hk l hl f)).mpr e,(same l hl (nz k hk l hl f)).mp f⟩,
    fun f => (same l hl (nz k hk j hj f.1)).mpr f.2⟩

theorem Split.cross (p : Prime E) (s : Split E v S T) (r : Split (Naji.flip E v) v R U) :
    (S ∩ R).ncard ≤ 1 ∨ (T ∩ U).ncard ≤ 1 := by
  obtain ⟨x,y,a⟩ := s.rect.factor
  obtain ⟨u,z,b⟩ := r.rect.factor
  by_contra! hh
  have aux (i : V) (hi : i ∈ T) (j : V) (hj : j ∈ S) : E i j ↔ y i ∧ x j := by
    rw [p.swap,a j hj i hi,and_comm]
  have aux' (i : V) (hi : i ∈ U) (j : V) (hj : j ∈ R) : Naji.flip E v i j ↔ z i ∧ u j := by
    rw [(p.flip v).swap,b j hj i hi,and_comm]
  obtain ⟨i,hi,j,hj,e,f,g⟩ := p.dimension s r a b hh.1
  obtain ⟨k,hk,l,hl,t,w,h⟩ := p.dimension (s.rev p) (r.rev (p.flip v)) aux aux' hh.2
  have orth (i : V) (hi : i ∈ S ∩ R) (j : V) (hj : j ∈ T ∩ U) :
      ortho (signature x u E v i) (signature y z E v j) := by
    have eq := b i hi.2 j hj.2
    have hn : i ≠ j := fun e => (s.only hi.1).2 (e ▸ hj.1)
    rw [flip, a i hi.1 j hj.1] at eq
    simp only [ortho,signature]
    tauto
  exact ortho_test _ _ _ _ e f t w g h
    (orth i hi k hk) (orth i hi l hl) (orth j hj k hk) (orth j hj l hl)

def PairCut (E : V → V → Prop) (v a b : V) :=
  a ≠ b ∧ a ≠ v ∧ b ≠ v ∧ Rectangle E {a,b} {a,b,v}ᶜ

theorem Split.duo (s : Split E v S T) (hs : S.ncard ≤ 2) : ∃ a b, PairCut E v a b := by
  obtain ⟨a,b,hab,rfl⟩ := ncard_eq_two.mp (le_antisymm hs s.left)
  refine ⟨a,b,hab,(s.only (show a ∈ _ by simp)).1,(s.only (show b ∈ _ by simp)).1,
    s.rect.mono Subset.rfl ?_⟩
  intro i hi
  simp at hi
  exact (s.exhaust i hi.2.2).resolve_left (by simp [hi.1,hi.2.1])

theorem Split.sum_le (s : Split E v S T) (r : Split (Naji.flip E v) v R U)
    (a : (S ∩ R).ncard ≤ 1) (b : (S ∩ U).ncard ≤ 1) [Finite V] : S.ncard ≤ 2 := by
  have h := ncard_le_ncard (show S ⊆ (S ∩ R) ∪ (S ∩ U) from fun i hi =>
    (r.exhaust i (s.only hi).1).imp (fun hr => ⟨hi,hr⟩) (fun hu => ⟨hi,hu⟩))
  have := ncard_union_le (S ∩ R) (S ∩ U)
  omega

theorem Split.two (p : Prime E) (s : Split E v S T) (r : Split (Naji.flip E v) v R U) :
    (∃ a b, PairCut E v a b) ∨ (∃ a b, PairCut (Naji.flip E v) v a b) := by
  have := p.finite
  have pr := p.flip v
  have h : Split (flip (Naji.flip E v) v) v S T := by rwa [flip_twice _ _ (p.irref v)]
  have a := s.cross p r
  have b := s.cross p (r.rev pr)
  rcases a with a|a <;> rcases b with b|b
  · exact .inl (s.duo (s.sum_le r a b))
  · rw [inter_comm] at a b
    exact .inr (r.duo (r.sum_le h a b))
  · rw [inter_comm] at a b
    exact .inr ((r.rev pr).duo ((r.rev pr).sum_le h b a))
  · exact .inl ((s.rev p).duo ((s.rev p).sum_le r b a))

end Rank2.Internal.Naji
