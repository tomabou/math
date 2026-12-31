import Rank2.Internal.NajiCross
/-! Simplifying a two-vertex side by local complementation. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open Set
variable {V : Type} {E : V → V → Prop} {v a b c w : V}

structure Two (E : V → V → Prop) (v a b : V) : Prop where
  diff : a ≠ b
  left : E v a
  right : E v b
  only : ∀ i, E v i → i = a ∨ i = b

theorem Two.rev (h : Two E v a b) : Two E v b a :=
  ⟨h.diff.symm,h.right,h.left,fun i e => (h.only i e).symm⟩

theorem Two.of_prime (p : Prime E) (hva : v ≠ a) (hvb : v ≠ b)
    (h : ∀ i, E v i → i = a ∨ i = b) : Two E v a b :=
  let q := p.saturated v a b hva hvb h
  ⟨q.1,q.2.1,q.2.2,h⟩

theorem Two.excl (h : Two E v a b) (ha : c ≠ a) (hb : c ≠ b) : ¬E v c :=
  fun e => (h.only _ e).elim ha hb

theorem Two.change (h : Two E v a b) (hh : ¬E c v) : Two (flip E c) v a b :=
  ⟨h.diff,(flip_far hh a).mpr h.left,(flip_far hh b).mpr h.right,
    fun i e => h.only i ((flip_far hh i).mp e)⟩

theorem Two.at_pivot (h : Two E v a b) (p : Prime E) : Two (flip E v) v a b :=
  h.change (p.irref v)

structure Same (E : V → V → Prop) (v a b : V) : Prop where
  diff : a ≠ b
  avoid : b ≠ v
  touch : E v a
  far : ¬E v b
  twin : ∀ i, i ≠ a → i ≠ b → i ≠ v → (E a i ↔ E b i)

theorem PairCut.classify (h : PairCut E v a b) (p : Prime E) :
    Two E a v b ∨ Two E b v a ∨ Same E v a b ∨ Same E v b a := by
  obtain ⟨hab,hav,hbv,s⟩ := h
  by_cases hx : ∃ x ∈ ({a,b,v}ᶜ : Set V), E a x
  case neg =>
    left
    apply Two.of_prime p hav hab
    intro i e
    by_contra! he
    exact hx ⟨i,by simp [(p.ne e).symm,he.1,he.2],e⟩
  by_cases hy : ∃ x ∈ ({a,b,v}ᶜ : Set V), E b x
  case neg =>
    right; left
    apply Two.of_prime p hbv hab.symm
    intro i e
    by_contra! he
    exact hy ⟨i,by simp [(p.ne e).symm,he.1,he.2],e⟩
  obtain ⟨x,hx,ex⟩ := hx
  obtain ⟨y,hy,ey⟩ := hy
  have twin (i : V) (hia : i ≠ a) (hib : i ≠ b) (hiv : i ≠ v) : E a i ↔ E b i := by
    have hi : i ∈ ({a,b,v}ᶜ : Set V) := by simp [hia,hib,hiv]
    exact ⟨fun e => (s.pair hi hy e ey).2,fun f => (s.pair hx hi ex f).1⟩
  have hn : ¬(E v a ↔ E v b) := by
    intro he
    apply p.twin hab
    intro i hia hib
    by_cases hiv : i = v
    · subst i; rwa [p.swap a v,p.swap b v]
    exact twin i hia hib hiv
  right; right
  by_cases e : E v a
  · left; exact ⟨hab,hbv,e,fun f => hn (iff_of_true e f),twin⟩
  · right; exact ⟨hab.symm,hav,by tauto,e,fun i hia hib hiv => (twin i hib hia hiv).symm⟩

theorem Same.adjacent (h : Same E v a b) (p : Prime E) (e : E a b) :
    Two (flip E b) a v b := by
  apply Two.of_prime (p.flip b) (p.ne h.touch).symm h.diff
  intro i hi
  by_contra! hn
  have hai := (p.flip b).ne hi
  rw [flip] at hi
  have := h.twin i hai.symm hn.2 hn.1
  have := p.symm e
  tauto

theorem Same.reduce (h : Same E v a b) (p : Prime E) (d : V) :
    ∃ F : V → V → Prop, Via E F ∧ Two F a v b ∧
      (Two E v a d → b ≠ d ∧ Two F v a d) := by
  by_cases e : E a b
  · refine ⟨_,Via.refl.step _,h.adjacent p e,?_⟩
    exact fun h' => ⟨fun he => h.far (he.symm ▸ h'.right),h'.change (mt p.symm h.far)⟩
  have eq : ∃ c, E b c ∧ (Two E v a d → c ≠ d) := by
    by_cases he : b = d
    · obtain ⟨c,-,-,ec⟩ := p.other b v h.avoid
      exact ⟨c,ec,fun hv => (h.far (he.symm ▸ hv.right)).elim⟩
    · obtain ⟨c,-,hd,ec⟩ := p.other b d he
      exact ⟨c,ec,fun _ => hd⟩
  obtain ⟨c,ec,hc⟩ := eq
  have hca : c ≠ a := fun he => e (p.symm (he ▸ ec))
  have hcb := (p.ne ec).symm
  have hcv : c ≠ v := fun he => h.far (p.symm (he ▸ ec))
  have ea := p.symm ((h.twin c hca hcb hcv).mpr ec)
  have eh : flip E c a b := (flip_on ea (p.symm ec) h.diff).mpr e
  have twin (i : V) (hia : i ≠ a) (hib : i ≠ b) (hiv : i ≠ v) : flip E c a i ↔ flip E c b i := by
    simp [flip,h.twin i hia hib hiv,ea,p.symm ec,Ne.symm hia,Ne.symm hib]

  refine ⟨_,(Via.refl.step c).step b,?_,?_⟩
  · apply Two.of_prime ((p.flip c).flip b) (p.ne h.touch).symm h.diff
    intro i hi
    by_contra! hn
    have hai := ((p.flip c).flip b).ne hi
    rw [flip] at hi
    have := twin i hai.symm hn.2 hn.1
    have := (p.flip c).symm eh
    tauto
  · intro hv
    have hvc := mt p.symm (hv.excl hca (hc hv))
    have hfar := mt (flip_far hvc b).mp h.far
    exact ⟨fun he => h.far (he.symm ▸ hv.right),
      (hv.change hvc).change (mt (p.flip c).symm hfar)⟩

theorem PairCut.degree2 (h : PairCut E v a b) (p : Prime E) :
    ∃ F : V → V → Prop, Via E F ∧ ∃ v a b, Two F v a b := by
  rcases h.classify p with h|h|h|h
  · exact ⟨E,.refl,_,_,_,h⟩
  · exact ⟨E,.refl,_,_,_,h⟩
  · obtain ⟨F,hF,t,-⟩ := h.reduce p v
    exact ⟨F,hF,_,_,_,t⟩
  · obtain ⟨F,hF,t,-⟩ := h.reduce p v
    exact ⟨F,hF,_,_,_,t⟩

end Rank2.Internal.Naji
