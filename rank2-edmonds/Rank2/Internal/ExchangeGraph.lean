import Rank2.Internal.PulseReverse

/-! Elementary facts about the graph away from a designated vertex. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Exchange
open Rank2.Prime (P Q R H Edge Far gap Standard clean Full Half Positive Silent)
open Pulse (Rigid)
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l t : Fin m}
    {s u x y : K}

theorem away_induct (hp : Naji.Prime (Edge W)) (t : Fin m)
    {p : Fin m → Prop}
    (h : ∀ i j, i ≠ t → j ≠ t → Edge W i j → p i → p j)
    (hi : i ≠ t) (hh : p i) (hj : j ≠ t) : p j := by
  by_contra he
  let S := {i | i ≠ t ∧ p i}
  have r : Naji.Rectangle (Edge W) S Sᶜ := by
    refine Naji.Rectangle.of_factor (Edge W · t) (· = t) ?_
    intro k hk l hl
    by_cases hl' : l = t
    · simp [hl']
    exact iff_of_false (fun e => hl ⟨hl',h k l hk.1 hl' e hk.2⟩) (fun e => hl' e.2)
  rcases hp.simple S r with h'|h'
  · obtain ⟨k,hk,hkt,e⟩ := hp.other i t hi
    exact hk (h' ⟨hkt,h i k hi hkt e hh⟩ ⟨hi,hh⟩)
  exact hj (h' (fun h => he h.2) (fun h => h.1 rfl))

theorem away_constant (hp : Naji.Prime (Edge W)) {A : Type} {f : Fin m → A}
    (h : ∀ i j, i ≠ t → j ≠ t → Edge W i j → f i = f j)
    (hi : i ≠ t) (hj : j ≠ t) : f i = f j :=
  away_induct hp t (p := fun k => f i = f k)
    (fun _ _ ha hb e g => g.trans (h _ _ ha hb e)) hi rfl hj

def Partial (W : Cells m K) (t i : Fin m) :=
  (∃ j, Edge W j t ∧ Edge W i j) ∧ (∃ j, Edge W j t ∧ H W i j = 0)

theorem outside (hp : Naji.Prime (Edge W)) {A : Type} (f : Fin m → A)
    (h : ∀ i j, Far W i t → Far W j t → Edge W i j → f i = f j) (hi : Far W i t) :
    ∃ j, Far W j t ∧ f j = f i ∧ Partial W t j := by
  by_contra he
  let S := {j | Far W j t ∧ f j = f i}
  have hh (j) (hj : j ∈ S) (k) (hk : k ∈ Sᶜ) (e : Edge W j k) : Edge W k t := by
    intro g
    have hn : Far W k t := ⟨fun eq => e (by rw [eq]; exact hj.1.2),g⟩
    exact hk ⟨hn,(h j k hj.1 hn e).symm.trans hj.2⟩
  have hall (j) (hj : j ∈ S) (h' : ∃ k, Edge W k t ∧ Edge W j k)
      (k) (e : Edge W k t) : Edge W j k :=
    fun g => he ⟨j,hj.1,hj.2,h',k,e,g⟩
  have hr : Naji.Rectangle (Edge W) S Sᶜ := by
    refine Naji.Rectangle.of_factor (fun j => ∃ k, Edge W k t ∧ Edge W j k) (Edge W · t) ?_
    intro j hj k hk
    exact ⟨fun e => ⟨⟨k,hh j hj k hk e,e⟩,hh j hj k hk e⟩,fun hh => hall j hj hh.1 k hh.2⟩
  have hi' : i ∈ S := ⟨hi,rfl⟩
  rcases hp.simple S hr with hs|hs
  · have hi'' (j) (hj : j ≠ i) (e : Edge W i j) : Edge W j t :=
      hh i hi' j (fun g => hj (hs g hi')) e
    obtain ⟨j,hj,_,e⟩ := hp.other i t hi.1
    apply hp.twin hi.1
    intro k hk _
    exact ⟨fun e => hp.symm (hi'' k hk e),
      fun g => hall i hi' ⟨j,hi'' j hj e,e⟩ k (hp.symm g)⟩
  obtain ⟨j,e⟩ := hp.has t
  exact hp.ne e (hs (fun g => g.1.1 rfl) (fun g => hp.symm e g.1.2))

theorem any_four (hp : Naji.Prime (Edge W)) (t : Fin m) :
    ∃ i j k, i ≠ t ∧ j ≠ t ∧ k ≠ t ∧ i ≠ j ∧ j ≠ k ∧ i ≠ k := by
  have h := hp.large
  rw [Nat.card_eq_fintype_card,Fintype.card_fin] at h
  let a : Fin m := ⟨0,by omega⟩
  let b : Fin m := ⟨1,by omega⟩
  let c : Fin m := ⟨2,by omega⟩
  let d : Fin m := ⟨3,by omega⟩
  by_cases ha : t = a
  · exact ⟨b,c,d,by rw [ha]; simp [a,b,c,d]⟩
  by_cases hb : t = b
  · exact ⟨a,c,d,by rw [hb]; simp [a,b,c,d]⟩
  by_cases hc : t = c
  · exact ⟨a,b,d,by rw [hc]; simp [a,b,c,d]⟩
  exact ⟨a,b,c,Ne.symm ha, Ne.symm hb, Ne.symm hc, by simp [a,b,c]⟩

theorem off_far (hp : Naji.Prime (Edge W)) (t : Fin m) :
    ∃ i j, i ≠ t ∧ j ≠ t ∧ Far W i j := by
  by_contra hh
  have e (i j) (hi : i ≠ t) (hj : j ≠ t) (he : i ≠ j) :
      Edge W i j := fun h => hh ⟨i,j,hi,hj,he,h⟩
  have u (i j) (hi : i ≠ t) (hj : j ≠ t) (he : i ≠ j) : ¬(Edge W i t ↔ Edge W j t) := by
    intro h
    apply hp.twin he
    intro k hk hk'
    by_cases hkt : k = t
    · rw [hkt]; exact h
    exact iff_of_true (e i k hi hkt hk.symm) (e j k hj hkt hk'.symm)
  obtain ⟨i,j,k,hi,hj,hk,hij,hjk,hik⟩ := any_four hp t
  have a := u i j hi hj hij
  have b := u j k hj hk hjk
  have c := u i k hi hk hik
  tauto

end Rank2.Internal.Exchange
