import Rank2.Internal.Works

/-! A connected-prefix enumeration and its minimum-neighbour
priority map. Ranks themselves are a proof device. The machine
only writes the enumeration and the parent vector. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

variable {m k : ℕ} {A : Type} [Monoid A] {G : Web (Fin m) A}
    {o u v : Fin m} {S : Set (Fin m)} {σ f : Fin m → Fin m} {r : Fin m → ℕ}

def front (G : Web (Fin m) A) (o : Fin m) (S : Set (Fin m)) :=
  {x | x = o ∨ x ∈ S ∨ ∃ y ∈ S, G.edge x y}

structure Trail (G : Web (Fin m) A) (o : Fin m) (k : ℕ)
    (S : Set (Fin m)) (σ f : Fin m → Fin m) (r : Fin m → ℕ) : Prop where
  slot : ∀ i : Fin m, i.val < k → σ i ∈ S ∧ r (σ i) = i.val
  mark : ∀ x ∈ S, r x < k ∧ ∀ i : Fin m, i.val = r x → σ i = x
  step : ∀ x ∈ S, x ≠ o → r (f x) < r x
  first : ∀ x ∈ front G o S, x ≠ o →
    f x ∈ S ∧ G.edge x (f x) ∧ ∀ y ∈ S, G.edge x y → r (f x) ≤ r y

namespace Trail

theorem start (G : Web (Fin m) A) (o : Fin m) : Trail G o 0 ∅ id id (fun _ => 0) := by
  refine ⟨fun i hi => False.elim (Nat.not_lt_zero _ hi),fun _ h => False.elim h,
    fun _ h => False.elim h,?_⟩
  intro x hx ho
  simp [front,ho] at hx

theorem distinct (h : Trail G o k S σ f r) (hk : k ≤ m) :
    ∀ x ∈ S, ∀ y ∈ S, r x = r y → x = y := by
  intro x hx y hy he
  let i : Fin m := ⟨r x,lt_of_lt_of_le (h.mark x hx).1 hk⟩
  exact ((h.mark x hx).2 i rfl).symm.trans ((h.mark y hy).2 i he)

theorem complete (h : Trail G o m S σ f r) : S = Set.univ := by
  have hi : Function.Injective σ := by
    intro i j he
    exact Fin.ext (((h.slot i i.isLt).2.symm.trans (congrArg _ he)).trans (h.slot j j.isLt).2)
  have hs := Finite.surjective_of_injective hi
  exact Set.eq_univ_of_forall (fun x => by
    obtain ⟨i,rfl⟩ := hs x
    exact (h.slot i i.isLt).1)

theorem next (h : Trail G o k S σ f r) (hk : k < m) (hl : Linked G Set.univ) :
    ∃ x, x ∈ front G o S ∧ x ∉ S := by
  by_cases ho : o ∈ S
  · have hn : ¬ S = Set.univ := by
      intro he
      have hs : ∀ x, x ∈ S := by simp [he]
      let t (x) : Fin k := ⟨r x,(h.mark x (hs _)).1⟩
      have hi : Function.Injective t :=
        fun x y e => h.distinct hk.le x (hs _) y (hs _) (congrArg Fin.val e)
      have hh := Fintype.card_le_of_injective t hi
      simp only [Fintype.card_fin] at hh
      omega
    have hn' : (Set.univ \ S).Nonempty :=
      Set.sdiff_nonempty.mpr (fun h' => hn (Set.Subset.antisymm (Set.subset_univ _) h'))
    obtain ⟨x,hx,y,hy,he⟩ := hl _ (Set.subset_univ _) ⟨o,ho⟩ hn'
    exact ⟨y,.inr (.inr ⟨x,hx,G.symm he⟩),hy.2⟩
  exact ⟨o,.inl rfl,ho⟩

def assign (G : Web (Fin m) A) (o : Fin m) (S : Set (Fin m))
    (f : Fin m → Fin m) (u : Fin m) : Fin m → Fin m := by
  classical
  exact fun x => if x ∈ front G o S then f x else u

theorem near (hu : u ∈ front G o S) (x : Fin m) :
    x ∈ front G o (insert u S) ↔ x ∈ front G o S ∨ G.edge x u := by
  simp only [front,Set.mem_ofPred_eq,Set.mem_insert_iff] at *
  constructor
  · rintro (rfl|(rfl|h)|⟨y,(rfl|hy),he⟩)
    · exact .inl (.inl rfl)
    · exact .inl hu
    · exact .inl (.inr (.inl h))
    · exact .inr he
    · exact .inl (.inr (.inr ⟨y,hy,he⟩))
  · rintro ((h|h|h)|h)
    · exact .inl h
    · exact .inr (.inl (.inr h))
    · obtain ⟨y,hy,he⟩ := h
      exact .inr (.inr ⟨y,.inr hy,he⟩)
    · exact .inr (.inr ⟨u,.inl rfl,h⟩)

theorem add (h : Trail G o k S σ f r) (hk : k < m) (hu : u ∈ front G o S) (hn : u ∉ S) :
    Trail G o (k+1) (insert u S) (Function.update σ ⟨k,hk⟩ u)
      (assign G o S f u) (Function.update r u k) := by
  classical
  have he (x) (hx : x ∈ S) : Function.update r u k x = r x :=
    Function.update_of_ne (show x ≠ u from fun e => hn (e ▸ hx)) ..
  have hf (x) (hx : x ∈ front G o S) : assign G o S f u x = f x := by simp [assign,hx]
  have hr : Function.update r u k u = k := Function.update_self ..
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    by_cases hi' : i.val = k
    · rw [Fin.ext (show i.val = (⟨k,hk⟩ : Fin m).val from hi'),Function.update_self]
      exact ⟨.inl rfl,hr⟩
    · rw [Function.update_of_ne (show i ≠ ⟨k,hk⟩ from fun e => hi' (congrArg Fin.val e))]
      obtain ⟨hx,hh⟩ := h.slot i (by omega)
      exact ⟨.inr hx,(he _ hx).trans hh⟩
  · rintro x (rfl|hx)
    · refine ⟨by rw [hr]; omega,fun i hi => ?_⟩
      rw [Fin.ext (show i.val = (⟨k,hk⟩ : Fin m).val from hi.trans hr),Function.update_self]
    · have hm := h.mark _ hx
      rw [he x hx]
      refine ⟨Nat.lt_succ_of_lt hm.1,fun i hi => ?_⟩
      rw [Function.update_of_ne (show i ≠ ⟨k,hk⟩ from fun e =>
        hm.1.ne (hi.symm.trans (congrArg Fin.val e)))]
      exact hm.2 i hi
  · intro x hx ho
    have ht : x ∈ front G o S := hx.elim (fun e => e.symm ▸ hu) (fun hh => .inr (.inl hh))
    have hm := h.first x ht ho
    rw [hf x ht,he _ hm.1]
    rcases hx with rfl|hx
    · rw [hr]; exact (h.mark _ hm.1).1
    · rw [he _ hx]; exact h.step x hx ho
  · intro x hx ho
    by_cases ht : x ∈ front G o S
    · have hm := h.first x ht ho
      rw [hf x ht]
      refine ⟨.inr hm.1,hm.2.1,?_⟩
      rintro y (rfl|hy) hy'
      · rw [he _ hm.1,hr]; exact (h.mark _ hm.1).1.le
      · rw [he _ hm.1,he _ hy]; exact hm.2.2 _ hy hy'
    rw [show assign G o S f u x = u by simp [assign,ht]]
    refine ⟨.inl rfl,((near hu x).mp hx).resolve_left ht,?_⟩
    rintro y (rfl|hy) hy'
    · exact le_rfl
    · exact (ht (.inr (.inr ⟨y,hy,hy'⟩))).elim

end Trail
end Rank2.Internal.Cut

