import NR53.EventBound

/-! Build the endpoint family over the same coordinates. No new
axis is created when a collection of parts is joined. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical Stages
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {i j : I} {k l : H}
  {B : Matrix I I F} {c : I → F} {p : I → ℤ} {u : ℤ} {t : ℕ}

namespace Guide
variable (g : Guide E)

abbrev Heads := {i : I // g.stage.pin i = i}
abbrev Others := {i : I // g.stage.pin i ≠ i}

def toHead (i : I) : g.Heads := ⟨g.stage.pin i,g.stage.fixed i⟩

omit [Fintype U] in
theorem partner (i : I) : ∃ j, R.ofAxis j = R.ofAxis i ∧ j ≠ i := by
  by_cases y : i = R.hub (R.ofAxis i)
  · obtain ⟨k,w⟩ := R.exists_tip (R.ofAxis i)
    exact ⟨R.tip k,w,fun e => R.diff k (by rw [e]; exact y)⟩
  · exact ⟨_,R.own _,Ne.symm y⟩

theorem together (e : R.ofAxis i = R.ofAxis j) :
    g.stage.pin i = g.stage.pin j := by rw [g.joined,point,point,e]

theorem has_other (k : g.Heads) : ∃ i : g.Others, g.toHead i.val = k := by
  obtain ⟨j,m,q⟩ := partner (R := R) k.val
  have e := (g.together m).trans k.property
  exact ⟨⟨j,by rw [e]; exact q.symm⟩,Subtype.ext e⟩

def family (B : Matrix I I F) (c : I → F) (h : Alt B) : Family F I g.Others where
  B := g.outside B
  c := g.pullRow c
  J j := biv (axis F j.val) (axis F (g.stage.pin j.val))
  form := g.outside_alt h
  dir _ := ⟨_,_,rfl⟩

def clusters (B : Matrix I I F) (c : I → F) (h : Alt B) :
    Hubs (g.family B c h) g.Heads where
  ofAxis := g.toHead
  hub := Subtype.val
  tip := Subtype.val
  own k := Subtype.ext k.property
  diff i := Ne.symm i.property
  cover i := by
    by_cases t : g.stage.pin i = i
    · exact Or.inl t.symm
    · exact Or.inr ⟨⟨i,t⟩,rfl⟩
  exists_tip := g.has_other
  direction _ := rfl

theorem aligned (h : Alt B) : Oriented g (g.clusters B c h) := by
  refine ⟨fun i j => ?_,fun i f => ite_eq_left f,fun i f => ite_eq_right f⟩
  exact Subtype.ext_iff.trans g.joined

theorem tone (s : Scene R B c p u) (t : ℕ) (i : I) :
    tint (g.advance p t (g.stage.pin i)) = tint (g.advance p t i) := by
  have old : tint (p (g.stage.pin i)) = tint (p i) := by
    by_cases e : E.full (R.ofAxis i)
    · by_cases y : g.stage.pin i = i
      · rw [y]
      have f (l : I) (w : g.stage.pin i = g.stage.pin l) (q : g.stage.pin i ≠ l) :
          p l % 2 = u % 2 := by
        apply s.falls g
        exact (g.falling _).mp (.inl ⟨by rw [← g.stage.common l,← w,g.stage.common]; exact (g.hot i).mpr e,by rw [← w]; exact q⟩)
      obtain ⟨j,q,n⟩ := partner (R := R) (g.stage.pin i)
      have a : tint (p (g.stage.pin i)) = tint (p j) := by
        rw [← s.parity j,q,s.parity]
      rw [a]; apply Fin.ext
      simp only [tint,f j (by rw [g.together q,g.stage.fixed]) n.symm,f i rfl y]
    · simp only [stage,who,e,↓reduceIte]; exact s.parity i
  have h := congrArg Fin.val old
  simp only [tint] at h
  apply Fin.ext
  simp only [tint,advance,g.speed,g.stage.common,g.stage.fixed,↓reduceIte]
  split_ifs <;> simp <;> omega

end Guide
end NR53.Skew.Hubs
