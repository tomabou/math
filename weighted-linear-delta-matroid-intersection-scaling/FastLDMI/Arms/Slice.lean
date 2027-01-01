import FastLDMI.Arms.One

/-! # The balanced decomposition for a terminal flag

At a fork, survey the smaller side once. Its missed residue has zero
contact with the other side. The active components are already final.
-/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g : V → K}
    {X : Site V K} {L P R : List (Site V K)}

inductive Slice (h : V → V) (B : Matrix V V K) :
    Finset V → List (Site V K) → Prop
  | nil : Clean h B ∅ → Slice h B ∅ []
  | one {X : Site V K} : Clean h B X.zone → X.Active h B →
      X.zone.card ≤ 2 → Slice h B X.zone [X]
  | join {s t u f g L P R} {Z : V → Site V K} {D : Finset V} :
      s.Nonempty → s.card ≤ t.card → Cross B s t f g →
      (∃ j ∈ t, g j ≠ 0) → Survey h B s f Z D → Poured h B s Z D P u →
      Slice h B u L → Slice h B t R → Slice h B (s ∪ t) (P ++ L ++ R)

namespace Slice

theorem clean (a : Slice h B s L) : Clean h B s := by
  induction a with
  | nil c => exact c
  | one c _ _ => exact c
  | join _ _ k _ w _ _ _ _ y => exact w.clean.join y k

theorem march (a : Slice h B s L) : March h B s L ∅ := by
  induction a with
  | nil => exact .nil _
  | one _ x _ =>
    exact .cons x (union_empty _).symm ⟨disjoint_empty_right _,by simp⟩ (.nil _)
  | join _ _ k _ w p _ _ l r =>
    exact ((w.in_cut p k).join (l.finish (w.residue p k))).join r

theorem size (a : Slice h B s L) {Y : Site V K} (e : Y ∈ L) :
    Y.zone.card ≤ 2 ∨ 2 * Y.zone.card ≤ s.card := by
  induction a with
  | nil => simp at e
  | one _ _ m =>
    rw [List.mem_singleton.mp e];exact Or.inl m
  | @join s t u _ _ L P R _ _ _ b k _ w p l r ihl ihr =>
    rw [card_union_of_disjoint k.disjoint]
    rcases List.mem_append.mp e with m | m
    · rcases List.mem_append.mp m with n | n
      · have y := card_le_card (p.march.member n).2.1
        omega
      have x := card_le_card p.march.sub
      specialize ihl n
      omega
    specialize ihr m
    omega

theorem small (a : Slice h B s L) (n : 2 < s.card) (m : X ∈ L) :
    2 * X.zone.card ≤ s.card := by
  have b := a.clean.whole.even a.clean.binary
  have q := a.size m
  omega

theorem joinable (d : Axis V) (m : s.Nonempty) (n : s.card ≤ t.card)
    (l : Clean h B s) (r : Clean h B t) (k : Cross B s t f g)
    (ih : ∀ q ⊂ s ∪ t, Clean h B q → ∃ L, Slice h B q L) :
    ∃ M, Slice h B (s ∪ t) M := by
  classical
  have y := card_pos.mpr m
  have p : t.Nonempty := card_pos.mp (y.trans_le n)
  obtain ⟨f,g,c,b⟩ := k.both p
  obtain ⟨_,_,_,_,_,_,w⟩ := ScanView.compute_part d l f
  obtain ⟨P,u,a⟩ := w.pour
  have i := card_le_card a.march.sub
  have e := card_union_of_disjoint c.disjoint
  have z : u ⊂ s ∪ t := ⟨a.march.sub.trans subset_union_left,
    fun l => not_le_of_gt (by omega : u.card < (s ∪ t).card) (card_le_card l)⟩
  have o : t ⊂ s ∪ t := ⟨subset_union_right,
    fun l => not_le_of_gt (by omega : t.card < (s ∪ t).card) (card_le_card l)⟩
  obtain ⟨L,hL⟩ := ih _ z (l.restrict a.march.sub (a.march.whole l.whole))
  obtain ⟨R,hR⟩ := ih _ o r
  exact ⟨_,.join m n c b w a hL hR⟩

theorem exists_slice (d : Axis V) (k : Clean h B s) : ∃ L, Slice h B s L := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases g : s.Nonempty
    · by_cases m : s.card ≤ 2
      · obtain ⟨p,y⟩ := g
        exact ⟨_,.one (X := singletonSite K s p) k (k.single y m) m⟩
      obtain ⟨q,e,n,w,f,g,c⟩ := k.side d (lt_of_not_ge m)
      have l := k.restrict e.1 w
      have r := k.restrict (sdiff_subset (s := s) (t := q)) (k.whole.diff w)
      have o := sdiff_nonempty.mpr e.2
      have eq := union_sdiff_of_subset e.1
      rcases le_total q.card (s \ q).card with a|a
      · rw [← eq] at ih ⊢
        exact joinable d n a l r c ih
      have eq' := (union_comm _ _).trans eq
      rw [← eq'] at ih ⊢
      exact joinable d o a r l (c.swap k.alt) ih
    rw [not_nonempty_iff_eq_empty.mp g] at k ⊢
    exact ⟨_,.nil k⟩

end Slice
end FastLDMI.Arms
