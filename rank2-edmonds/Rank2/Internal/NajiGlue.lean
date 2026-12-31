import Rank2.Internal.NajiPaint
/-! Group endpoints by the sides of all chords joining opposite-colored
endpoints. Every group has a representative on a marked chord. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open scoped Classical
open Set
variable {V : Type} {E : V → V → Prop} {M : V → Prop} {p m : V → ℕ}
    {g : V → Bit} {i j k : V} {c s : Bit} {x y z : ℕ}

def Glue (M : V → Prop) (p m : V → ℕ) (g : V → Bit) (c : Bit) (x y : ℕ) :=
  ∀ a b, Paint M p m g (opp c) a → Paint M p m g (opp c) b →
    span a b x = span a b y

theorem Glue.refl (M : V → Prop) (p m : V → ℕ) (g : V → Bit) (c : Bit) (x : ℕ) :
    Glue M p m g c x x := fun _ _ _ _ => rfl

theorem Glue.symm (h : Glue M p m g c x y) : Glue M p m g c y x :=
  fun a b ha hb => (h a b ha hb).symm

theorem Glue.trans (h : Glue M p m g c x y) (k : Glue M p m g c y z) :
    Glue M p m g c x z := fun a b ha hb => (h a b ha hb).trans (k a b ha hb)

theorem Oriented.glue (q : Oriented E M p m g) (hi : ¬M i) :
    Glue M p m g (g i) (p i) (m i) := by
  intro a b ha hb
  obtain ⟨ap,am,as'⟩ := q.clear hi ha
  obtain ⟨bp,bm,bs⟩ := q.clear hi hb
  apply sub_eq_zero.mp
  rw [← chord, chord_switch ap am bp bm, chord,as',bs,sub_self]

theorem Oriented.glue_side (q : Oriented E M p m g) (hi : ¬M i) (s : Bit) :
    Glue M p m g (g i) (select p m i s) (p i) := by
  rcases binary s with rfl|rfl
  · rw [select_zero]; exact (q.glue hi).symm
  · rw [select_one]; exact Glue.refl _ _ _ _ _ _

theorem Oriented.glue_inside (q : Oriented E M p m g) (hi : ¬M i)
    (hx : Paint M p m g (g i) x) (hn : x ≠ p i) (hm : x ≠ m i)
    (e : span (p i) (m i) x = 1) : Glue M p m g (g i) (p i) x := by
  intro a b ha hb
  obtain ⟨ap,am,as'⟩ := q.clear hi ha
  obtain ⟨bp,bm,bs⟩ := q.clear hi hb
  by_cases ab : a = b
  · subst b
    simp [span]
  have xa : x ≠ a := fun he => ne_opp _ (q.unique hx (he.symm ▸ ha))
  have xb : x ≠ b := fun he => ne_opp _ (q.unique hx (he.symm ▸ hb))
  have d := exclusive (q.apart i i) ab ap.symm bp.symm am.symm bm.symm hn hm xa xb
    (as'.trans bs.symm) (q.glue hi a b ha hb)
  exact (d.resolve_left (by rw [as',e]; exact one_ne_zero)).symm

theorem Oriented.glue_neighbor (q : Oriented E M p m g) (hi : ¬M i) (hj : M j) (e : E i j) :
    Glue M p m g (g i) (p i) (select p m j (g i)) := by
  have ne := q.apart_of_select (q.prime.ne e) (g i)
  exact q.glue_inside hi (Paint.pivot hj p m g _) ne.1 ne.2
    ((q.mix hi hj (g i)).trans (test_one.mpr ⟨e,rfl⟩))

theorem Oriented.glue_edge (q : Oriented E M p m g) (hi : ¬M i) (hj : ¬M j) (e : E i j) :
    Glue M p m g (g i) (p i) (p j) := by
  obtain ⟨s,hs⟩ : ∃ s, span (p i) (m i) (select p m j s) = 1 := by
    rcases binary (labels p m i j) with h|h
    · exact ⟨0,by rw [select_zero,q.toDiagram.close e,h]; decide⟩
    · exact ⟨1,by rw [select_one]; exact h⟩
  have ne := q.apart_of_select (q.prime.ne e) s
  have he := q.mono i j hi hj e
  have ax := Paint.outer hj p m g s
  rw [← he] at ax
  have t := q.glue_inside hi ax ne.1 ne.2 hs
  rw [he] at t ⊢
  exact t.trans (q.glue_side hj s)

theorem Oriented.rep_outer (q : Oriented E M p m g) (hi : ¬M i) :
    ∃ j, M j ∧ Glue M p m g (g i) (p i) (select p m j (g i)) := by
  by_contra! hn
  let D := {k | ¬M k ∧ g i = g k ∧ Glue M p m g (g i) (p i) (p k)}
  have hsub : Dᶜ.Subsingleton := by
    refine q.firm D ⟨i,hi,rfl,Glue.refl _ _ _ _ _ _⟩ ?_
    intro j hj k hk e
    have h : g i = g j := hj.2.1
    by_cases mk : M k
    · apply False.elim
      apply hn k mk
      have a := q.glue_neighbor hj.1 mk e
      rw [← h] at a
      exact hj.2.2.trans a
    · have a := q.glue_edge hj.1 mk e
      rw [← h] at a
      exact (hk ⟨mk,h.trans (q.mono _ _ hj.1 mk e),hj.2.2.trans a⟩).elim
  obtain ⟨x,hx,y,hy,hxy⟩ := q.many
  exact hxy (hsub (fun h => h.1 hx) (fun h => h.1 hy))

theorem Oriented.rep (q : Oriented E M p m g) (hx : Paint M p m g c x) :
    ∃ j, M j ∧ Glue M p m g c x (select p m j c) := by
  obtain ⟨i,s,rfl,rfl⟩ := hx
  by_cases hi : M i
  · rw [ite_eq_left hi]
    exact ⟨i,hi,Glue.refl _ _ _ _ _ _⟩
  · rw [ite_eq_right hi]
    obtain ⟨j,hj,hg⟩ := q.rep_outer hi
    exact ⟨j,hj,(q.glue_side hi s).trans hg⟩

end Rank2.Internal.Naji
