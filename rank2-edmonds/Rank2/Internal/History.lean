import Rank2.Internal.Atomic

/-! Finishing order for directed strongly connected components.
Use one time array. Discovery times on the open vertices describe
the DFS stack. Upon popping a vertex, replace its discovery time by
its finishing time. A step can find the top by one scan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut.Scc

variable {V : Type} {E : V → V → Prop} {S F T : Set V}
    {r : V → ℕ} {k : ℕ} {i j x y u v : V}

def Closed (E : V → V → Prop) (S : Set V) :=
  ∀ i ∈ S, ∀ j, E i j → j ∈ S

def Leads (E : V → V → Prop) (i j : V) :=
  ∀ T, Closed E T → i ∈ T → j ∈ T

theorem Leads.refl (E : V → V → Prop) (i : V) : Leads E i i :=
  fun _ _ h => h

theorem Leads.edge (h : E i j) : Leads E i j :=
  fun _ hc hi => hc i hi j h

theorem Leads.trans (h : Leads E i j) (h' : Leads E j u) : Leads E i u :=
  fun T hc hi => h' T hc (h T hc hi)

def Highest (r : V → ℕ) (S : Set V) (x : V) :=
  x ∈ S ∧ ∀ y ∈ S, r y ≤ r x

structure History (E : V → V → Prop) (S F : Set V) (r : V → ℕ) (k : ℕ) : Prop where
  sub : F ⊆ S
  count : S.ncard + F.ncard = k
  bound : ∀ x ∈ S, r x < k
  inj : Set.InjOn r S
  expose : ∀ x ∈ F, ∀ y, E x y → y ∈ S
  stack : ∀ x ∈ S \ F, ∀ y ∈ S \ F, r x ≤ r y → Leads E x y
  span : ∀ u ∈ F, ∀ v, E u v → ∀ y ∈ F, r u ≤ r y →
    (v ∈ F → r y ≤ r v) → Leads E v y

namespace History

theorem empty (E : V → V → Prop) : History E ∅ ∅ (fun _ => 0) 0 := by
  constructor <;> simp [Set.InjOn]

variable [Finite V]

theorem push [DecidableEq V] (h : History E S F r k) (hx : x ∉ S)
    (hl : ∀ y ∈ S \ F, Leads E y x) :
    History E (insert x S) F (Function.update r x k) (k+1) := by
  have he (t) (ht : t ∈ S) : Function.update r x k t = r t :=
    Function.update_of_ne (show t ≠ x from fun e => hx (e ▸ ht)) ..
  refine ⟨h.sub.trans (Set.subset_insert ..),?_,?_,?_,?_,?_,?_⟩
  · rw [Set.ncard_insert_of_notMem hx]; have := h.count; omega
  · rintro t (rfl|ht)
    · rw [Function.update_self]; omega
    · rw [he _ ht]; exact Nat.lt_succ_of_lt (h.bound _ ht)
  · rintro a (ha|ha) b (hb|hb) hh
    · exact ha.trans hb.symm
    · rw [ha,Function.update_self,he _ hb] at hh
      exact (h.bound _ hb).ne hh.symm |>.elim
    · rw [hb,Function.update_self,he _ ha] at hh
      exact (h.bound _ ha).ne hh |>.elim
    · rw [he _ ha,he _ hb] at hh
      exact h.inj ha hb hh
  · exact fun _ hu _ huv => .inr (h.expose _ hu _ huv)
  · rintro a ⟨(ha|ha),ha'⟩ b ⟨(hb|hb),hb'⟩ hh
    · rw [ha,hb]; exact Leads.refl E x
    · rw [ha,Function.update_self,he _ hb] at hh
      exact ((h.bound _ hb).not_ge hh).elim
    · rw [hb]; exact hl _ ⟨ha,ha'⟩
    · rw [he _ ha,he _ hb] at hh
      exact h.stack _ ⟨ha,ha'⟩ _ ⟨hb,hb'⟩ hh
  · intro a ha b hab t ht hab' hbt
    have hb := h.expose _ ha _ hab
    rw [he _ (h.sub ha),he _ (h.sub ht)] at hab'
    rw [he _ hb,he _ (h.sub ht)] at hbt
    exact h.span _ ha _ hab _ ht hab' hbt

theorem pop [DecidableEq V] (h : History E S F r k) (hx : Highest r (S \ F) x)
    (hn : ∀ y, E x y → y ∈ S) :
    History E S (insert x F) (Function.update r x k) (k+1) := by
  have he (t) (ht : t ∈ F) : Function.update r x k t = r t :=
    Function.update_of_ne (show t ≠ x from fun e => hx.1.2 (e ▸ ht)) ..
  have hb (t) (ht : t ∈ F) := h.bound _ (h.sub ht)
  have ha (t) (ht : t ∈ S) (ht' : t ∈ insert x F → k ≤ Function.update r x k t) :
      Leads E t x := by
    by_cases htf : t ∈ F
    · have hv := ht' (.inr htf)
      rw [he _ htf] at hv
      exact ((hb _ htf).not_ge hv).elim
    · exact h.stack _ ⟨ht,htf⟩ _ hx.1 (hx.2 _ ⟨ht,htf⟩)
  refine ⟨Set.insert_subset hx.1.1 h.sub,?_,?_,?_,?_,?_,?_⟩
  · rw [Set.ncard_insert_of_notMem hx.1.2]; have := h.count; omega
  · intro t ht
    by_cases e : t = x
    · rw [e,Function.update_self]; omega
    · rw [Function.update_of_ne e]; exact Nat.lt_succ_of_lt (h.bound _ ht)
  · intro a ha b hb hh
    by_cases ea : a = x
    · by_cases eb : b = x
      · exact ea.trans eb.symm
      · rw [ea,Function.update_self,Function.update_of_ne eb] at hh
        exact (h.bound _ hb).ne hh.symm |>.elim
    · by_cases eb : b = x
      · rw [eb,Function.update_self,Function.update_of_ne ea] at hh
        exact (h.bound _ ha).ne hh |>.elim
      · rw [Function.update_of_ne ea,Function.update_of_ne eb] at hh
        exact h.inj ha hb hh
  · rintro a (rfl|ha)
    · exact hn
    · exact h.expose _ ha
  · intro a ha b hb hh
    rw [Function.update_of_ne (show a ≠ x from fun e => ha.2 (.inl e)),
      Function.update_of_ne (show b ≠ x from fun e => hb.2 (.inl e))] at hh
    exact h.stack _ ⟨ha.1,fun h' => ha.2 (.inr h')⟩ _
      ⟨hb.1,fun h' => hb.2 (.inr h')⟩ hh
  · intro a ha' b hab t ht' hat hbt
    have hbs : b ∈ S := ha'.elim (fun e => hn b (e ▸ hab)) (fun hu => h.expose _ hu _ hab)
    rcases ht' with ht|ht
    · rw [ht,Function.update_self] at hbt
      rw [ht]; exact ha _ hbs hbt
    rcases ha' with ea|ha'
    · rw [ea,Function.update_self,he _ ht] at hat
      exact ((hb _ ht).not_ge hat).elim
    rw [he _ ha',he _ ht] at hat
    refine h.span _ ha' _ hab _ ht hat ?_
    intro hfb
    have ht' := hbt (.inr hfb)
    rwa [he _ hfb,he _ ht] at ht'

end History
end Rank2.Internal.Cut.Scc

