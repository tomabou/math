import Rank2.Internal.Rectangle4

/-! A forward and a reverse tree of the distinguishability digraph
suffice to protect an anchor. The schedules may contain padding steps. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m n : ℕ} {K : Type} [Field K] {W Z : Cells m K}
    {V F S : Set (Fin m)} {i j p q v x y : Fin m} {u : Bool}
    {E G : Fin m → Fin m → Prop} {a b : Fin m → Fin m}

def seen (q : Fin m) (b : Fin m → Fin m) (n : ℕ) :=
  {x | x = q ∨ ∃ i : Fin m, i.val < n ∧ b i = x}

def Past (E : Fin m → Fin m → Prop) (V : Set (Fin m)) (q : Fin m)
    (a b : Fin m → Fin m) (n : ℕ) :=
  q ∈ V ∧ ∀ i : Fin m, i.val < n → a i ∈ seen q b i.val ∧ b i ∈ V ∧
    (a i = b i ∨ E (a i) (b i))

def Tour (E : Fin m → Fin m → Prop) (V : Set (Fin m)) (q : Fin m)
    (a b : Fin m → Fin m) := Past E V q a b m ∧ seen q b m = V

theorem seen_zero (q : Fin m) (b : Fin m → Fin m) : seen q b 0 = {q} := by
  ext; simp [seen]

theorem seen_add (q : Fin m) (b : Fin m → Fin m) (i : Fin m) :
    seen q b (i.val+1) = insert (b i) (seen q b i.val) := by
  ext x
  constructor
  · rintro (he|⟨j,hj,rfl⟩)
    · exact .inr (.inl he)
    by_cases hh : j = i
    · subst j; exact .inl rfl
    · exact .inr (.inr ⟨j,by omega,rfl⟩)
  · rintro (rfl|he|⟨j,hj,rfl⟩)
    · exact .inr ⟨i,by omega,rfl⟩
    · exact .inl he
    · exact .inr ⟨j,by omega,rfl⟩

theorem Past.sub (h : Past E V q a b n) : seen q b n ⊆ V := by
  rintro _ (rfl|⟨i,hi,rfl⟩)
  · exact h.1
  · exact (h.2 _ hi).2.1

theorem Past.mono (h : Past E V q a b n) {r : ℕ} (hr : r ≤ n) : Past E V q a b r :=
  ⟨h.1,fun _ hi => h.2 _ (hi.trans_le hr)⟩

theorem Past.closed (h : Past E V q a b n) (he : Stable E V S) (hq : q ∈ S) :
    seen q b n ⊆ S := by
  induction n with
  | zero => rw [seen_zero]; exact Set.singleton_subset_iff.mpr hq
  | succ n ih =>
    have ha := ih (h.mono (Nat.le_succ _))
    by_cases hh : n < m
    · let i : Fin m := ⟨n,hh⟩
      change seen q b (i.val+1) ⊆ S
      rw [seen_add]
      obtain ⟨h₁,h₂,h₃⟩ := h.2 i (Nat.lt_succ_self _)
      apply Set.insert_subset _ ha
      rcases h₃ with hg|hg
      · rw [← hg]; exact ha h₁
      · exact he _ (ha h₁) _ h₂ hg
    · rintro _ (hg|⟨i,hi,rfl⟩)
      · exact ha (.inl hg)
      · exact ha (.inr ⟨i,by omega,rfl⟩)

theorem Tour.all (h : Tour E V q a b) (he : Stable E V S) (hq : q ∈ S) : V ⊆ S :=
  h.2 ▸ h.1.closed he hq

theorem Tour.change (h : Tour E V q a b)
    (he : ∀ i, E (a i) (b i) → G (a i) (b i)) : Tour G V q a b :=
  ⟨⟨h.1.1,fun i hi => ⟨(h.1.2 i hi).1,(h.1.2 i hi).2.1,
    (h.1.2 i hi).2.2.imp id (he i)⟩⟩,h.2⟩

theorem Tour.strong {c d : Fin m → Fin m} (h : Tour E V q a b)
    (g : Tour (flip E) V q c d) : Spread E V := by
  rintro S hs ⟨x,hx⟩ he
  have hq : q ∈ S := by
    by_contra hn
    have hf : Stable (flip E) V (V \ S) :=
      fun _ hi _ hj hh => ⟨hj,fun hm => hi.2 (he _ hm _ hi.1 hh)⟩
    exact (g.all hf ⟨g.1.1,hn⟩ (hs hx)).2 hx
  exact Set.Subset.antisymm hs (h.all he hq)

omit [Field K] in
def points (W : Cells m K) (v : Fin m) (x y : Fin m) := ¬Identical W v x y

omit [Field K] in
theorem Prime.points (h : Prime W V) (hv : v ∈ V) :
    Spread (Star.points W v) (V \ {v}) := by
  rintro S hs ⟨x,hx⟩ he
  have hu : Uniform W (insert v S) V := by
    intro i hi j hj y hy
    have hh (z) (hz : z ∈ insert v S) : Identical W v z y := by
      rcases hz with rfl|hz
      · exact identical_refl _ _ _
      by_contra hn
      exact hy.2 (.inr (he _ hz _ ⟨hy.1,fun e => hy.2 (.inl e)⟩ hn))
    exact (hh i hi).symm.trans (hh j hj)
  rcases h _ (Set.insert_subset hv (Set.Subset.trans hs Set.sdiff_subset)) hu with hh|hh
  · exact ((hs hx).2 (hh (.inr hx) (.inl rfl))).elim
  apply Set.Subset.antisymm hs
  intro i hi
  exact (show i ∈ insert v S from hh.symm ▸ hi.1).resolve_left hi.2

theorem Spread.transpose (h : Spread E V) : Spread (flip E) V := by
  rintro S hs ⟨x,hx⟩ he
  by_contra hn
  have ha : (V \ S).Nonempty := by
    by_contra hn'
    exact hn (Set.Subset.antisymm hs (fun y hy => by by_contra he; exact hn' ⟨y,hy,he⟩))
  have hf : Stable E V (V \ S) :=
    fun _ hi _ hj hh => ⟨hj,fun hm => hi.2 (he _ hm _ hi.1 hh)⟩
  have hh : x ∈ V \ S := by rw [h _ Set.sdiff_subset ha hf]; exact hs hx
  exact hh.2 hx

theorem Spread.single (h : Spread (points W v) (V \ {v})) (hg : BothColors W V)
    (hv : v ∈ V) (_hx : x ∈ V) (hn : x ≠ v) : ¬Kin W V v x := by
  intro he
  let S := pool W V v
  have hs := hg.clan hv
  have ha := hg.uniform hv
  have ht : Stable (points W v) (V \ {v}) (S \ {v}) := by
    intro i hi j hj hh
    refine ⟨?_,hj.2⟩
    by_contra hn
    exact hh (ha _ (kin_refl W hg.size hv) _ hi.1 _ ⟨hj.1,hn⟩)
  have hh := h _ (Set.sdiff_subset_sdiff hs.sub Set.Subset.rfl) ⟨x,he,hn⟩ ht
  apply hs.proper
  apply Set.Subset.antisymm hs.sub
  intro y hy
  by_cases hm : y = v
  · subst y; exact kin_refl W hg.size hv
  · exact (show y ∈ S \ {v} by rw [hh]; exact ⟨hy,hm⟩).1

end Rank2.Internal.Star
