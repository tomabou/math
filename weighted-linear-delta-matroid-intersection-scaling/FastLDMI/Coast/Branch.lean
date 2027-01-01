import FastLDMI.Coast.Exit

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Coast
open Arms Polar Port Gale
open Arms.Portal
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}


theorem extend (e : March q B s L t) (m : Mirror h q s) (c : Cross B s u 0 0) :
    Lane h q B (s ∪ u) L (t ∪ u) :=
  ⟨(of_march e m).journey.zero c,m.sub (by
    intro i n
    obtain ⟨a,b⟩ := mem_sdiff.mp n
    exact (mem_union.mp a).resolve_right (fun d => b (mem_union_right _ d)))⟩

theorem extend_empty (e : March q B s L ∅) (m : Mirror h q s) (c : Cross B s u 0 0) :
    Lane h q B (s ∪ u) L u := by simpa using extend e m c

theorem backward (c : Calm h B A.zone) (a : Bright h B A)
    (v : Lane h q B A.zone P ((s ∪ t) ∪ u)) (e : Cross B s t f g)
    (z : Cross B (s ∪ t) u 0 0) (k : Whole h t)
    (n : s.Nonempty) (m : ∃ i ∈ t, g i ≠ 0) :
    sees h B t g A.normal ∨ ∃ Y ∈ P, sees h B t g (B Y.pivot) := by
  let y := Arms.piece s (-f)
  have d : Cross B t (s ∪ u) g y := by
    refine ⟨disjoint_union_right.mpr ⟨e.disjoint.symm,z.disjoint.mono_left subset_union_right⟩,?_⟩
    intro i l j p
    rcases mem_union.mp p with w|w
    · rw [(e.swap c.alt).entries _ l _ w,show y j = (-f) j by simp [y,Arms.piece,w]]
    have h := disjoint_left.mp z.disjoint.symm w
    simp [z.entries _ (mem_union_right _ l) _ w,y,Arms.piece,
      show j ∉ s from fun r => h (mem_union_left _ r)]
  apply Journey.access _ c a k d (n.mono subset_union_left) m
  rw [←union_assoc,union_comm t s];exact v.journey

theorem origin (c : Calm h B A.zone) (a : Bright h B A)
    (b : Slice q B s L) (m : Mirror h q s) (v : Lane h q B A.zone P (s ∪ u))
    (n : Cross B s u 0 0) (e : N ++ X :: R = L) : Exit h q B A (P ++ N) X := by
  induction b generalizing P N R u with
  | nil => simp at e
  | one _ _ l =>
    have h : X ∈ [_] := e ▸ (show X ∈ N ++ X :: R by simp)
    rw [List.mem_singleton.mp h]; exact Or.inl l
  | @join s t w f g L M Y Z D d _ k z x o hL hY ihl ihy =>
    have j := m.sub (t := s) subset_union_left
    have b := m.sub (t := t) subset_union_right
    have r := b.calm c.fix hY.clean
    rw [List.append_assoc] at e
    rcases choose_block e with ⟨Q,h₁⟩|⟨Q,rfl,h₂⟩
    · refine Or.inr ⟨P,N,s,t,u,f,g,rfl,v,x.clean,j,r,k,?_,
        backward c a v k n r.whole d z⟩
      intro H a₀
      have hitM : H ∈ M := by
        rw [h₁];simp only [List.mem_append,List.mem_cons] at a₀ ⊢
        tauto
      obtain ⟨i,r,rfl⟩ := (o.cover H).mp hitM
      exact ⟨x.sub _ r,fun _ g => (x.exact _).mpr ⟨i,r,g⟩⟩
    have p := v.join (extend (x.in_cut o k) m n)
    have i := x.residue o k
    have j₁ := i.join_right (n.restrict (o.march.sub.trans subset_union_left) Subset.rfl)
    rw [union_assoc] at p
    have j₂ := j.sub o.march.sub
    rcases choose_block h₂.symm with ⟨J,b⟩|⟨J,g,r⟩
    · rw [← List.append_assoc]
      exact ihl j₂ p j₁ b.symm
    subst Q
    have y := p.join (extend_empty hL.march j₂ j₁)
    rw [← List.append_assoc,← List.append_assoc]
    exact ihy b y (n.restrict subset_union_right Subset.rfl) r.symm


end
end FastLDMI.Coast
