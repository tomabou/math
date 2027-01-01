import FastLDMI.Arms.Gap

/-! # Remembering the fork producing each terminal component -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {f g : V → K}
    {X A : Site V K} {L M P R : List (Site V K)}

omit [Fintype V] in
theorem Cross.join_right (a : Cross B s t f g) (b : Cross B s u f g) :
    Cross B s (t ∪ u) f g := by
  refine ⟨disjoint_union_right.mpr ⟨a.disjoint,b.disjoint⟩,?_⟩
  intro i m j n
  rcases mem_union.mp n with l|l
  · exact a.entries i m j l
  exact b.entries i m j l

theorem Slice.origin (d : Axis V) (k : Clean h B A.zone) (a : A.Active h B)
    (b : Slice h B s L) (q : March h B A.zone P (s ∪ u)) (n : Cross B s u 0 0)
    (e : M ++ X :: R = L) : Gap h B A (P ++ M) X := by
  induction b generalizing P M R u with
  | nil => simp at e
  | one _ _ l =>
    have h : X ∈ [_] := e ▸ (show X ∈ M ++ X :: R by simp)
    rw [List.mem_singleton.mp h]; exact Or.inl l
  | @join s t v f g L N Y Z D m _ c z w o hL hY ihl ihy =>
    rw [List.append_assoc] at e
    rcases choose_block e with ⟨Q,h₁⟩|⟨Q,rfl,h₂⟩
    · refine Or.inr ⟨P,M,s,t,u,f,g,rfl,q,w.clean,hY.clean,c,?_,
        gap_reach d k a q m c n hY.clean z⟩
      intro H j
      have hitM : H ∈ N := by
        rw [h₁];simp only [List.mem_append,List.mem_cons] at j ⊢
        tauto
      obtain ⟨i,r,rfl⟩ := (o.cover H).mp hitM
      exact ⟨w.sub _ r,fun _ g => (w.exact _).mpr ⟨i,r,g⟩⟩
    have p := q.join ((w.in_cut o c).zero n)
    have i := w.residue o c
    have j := i.join_right (n.restrict (o.march.sub.trans subset_union_left) Subset.rfl)
    rw [union_assoc] at p
    rcases choose_block h₂.symm with ⟨J,b⟩|⟨J,g,r⟩
    · rw [← List.append_assoc]
      exact ihl p j b.symm
    subst Q
    have x := p.join (hL.march.finish j)
    rw [← List.append_assoc,← List.append_assoc]
    exact ihy x (n.restrict subset_union_right Subset.rfl) r.symm

theorem Slice.gap (d : Axis V) (a : A.Active h B)
    (b : Slice h B A.zone (P ++ X :: R)) : Gap h B A P X := by
  apply origin d b.clean a b (P := []) (M := P) (u := ∅) (X := X) (R := R)
  · rw [union_empty];exact .nil _
  · exact ⟨disjoint_empty_right _,by simp⟩
  rfl

end FastLDMI.Arms
