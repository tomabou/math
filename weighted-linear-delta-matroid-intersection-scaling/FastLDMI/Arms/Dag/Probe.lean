import FastLDMI.Arms.Dag.Repaint

/-! # One complete test between original columns -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {s t w r A L J R : Finset I} {i j k a b c : I} {φ ψ : I → I}
    {M : I → Symbol I K} {ρ : I → K} {P Q : Script I K}

def restoreBoth (M : I → Symbol I K) (A : Finset I) (φ : I → I)
    (i j : I) (P : Script I K) : Script I K :=
  .lift (color A φ (φ i)) (M i) (.lift (color A φ (φ j)) (M j) P)

inductive Probe (M : I → Symbol I K) (A L : Finset I) (φ : I → I) (i j : I) :
    Finset I → (I → I) → Script I K → Prop
  | gone : (i ∉ L ∨ j ∉ L) → Probe M A L φ i j L φ .empty
  | none : i ∈ L → j ∈ L → i ∉ A → j ∉ A → Probe M A L φ i j L φ .empty
  | left : i ∈ L → i ∉ A → j ∈ A →
      Probe M A L φ i j (L.erase i) φ (.lift A (M j) (.say (M i).e))
  | right : j ∈ L → j ∉ A → i ∈ A →
      Probe M A L φ i j (L.erase j) φ (.lift A (M i) (.say (M j).e))
  | same : i ∈ A → j ∈ A → φ i = φ j → Probe M A L φ i j L φ .empty
  | merge {g a h b J w k P} : i ∈ A → j ∈ A → φ i ≠ φ j →
      Arrange (color A φ (φ i)) (φ i) (color A φ (φ j)) (φ j) g a h b →
      Duel M A φ L g a (M a) h b J w k P →
      Probe M A L φ i j J (repaint φ w k) (restoreBoth M A φ i j P)

omit [Fintype I] in
theorem color_apart (A : Finset I) (n : φ i ≠ φ j) :
    Disjoint (color A φ (φ i)) (color A φ (φ j)) :=
  disjoint_left.mpr fun _ a b => n ((mem_color.mp a).2.symm.trans (mem_color.mp b).2)

theorem probe_terminates (p : Paint (view M 0) A L φ) (i j : I) :
    ∃ J ψ P, Probe M A L φ i j J ψ P := by
  by_cases l : i ∉ L ∨ j ∉ L
  · exact ⟨_,_,_,.gone l⟩
  push Not at l
  by_cases n : i ∈ A
  · by_cases m : j ∈ A
    · by_cases e : φ i = φ j
      · exact ⟨_,_,_,.same n m e⟩
      obtain ⟨_,_,_,_,d⟩ := arrange (color A φ (φ i)) (φ i) (color A φ (φ j)) (φ j)
      have a := d.matchup p (p.root (p.fixed _ n)) (p.root (p.fixed _ m)) (color_apart A e)
      obtain ⟨_,_,_,_,v⟩ := duel_terminates (x := M _) a
      exact ⟨_,_,_,.merge n m e d v⟩
    exact ⟨_,_,_,.right l.2 m n⟩
  by_cases m : j ∈ A
  · exact ⟨_,_,_,.left l.1 n m⟩
  exact ⟨_,_,_,.none l.1 l.2 n m⟩

structure Report (M : I → Symbol I K) (A L : Finset I) (φ : I → I)
    (i j : I) (J : Finset I) (ψ : I → I) (P : Script I K) (ρ : I → K) : Prop where
  best : Sharp M L (M i) (M j) ρ P
  fail : P.Silent ρ → Fade (view M ρ) L J ∧ Paint (view M ρ) A J ψ ∧
    ∀ t ⊆ L, ¬Two (view M ρ) t (view M ρ i) (view M ρ j)

theorem Report.rev (v : Report M A L φ i j J ψ P ρ) : Report M A L φ j i J ψ P ρ := by
  refine ⟨v.best.rev,fun n => ?_⟩
  obtain ⟨f,g,y⟩ := v.fail n
  exact ⟨f,g,fun _ m k => y _ m k.rev⟩

theorem Report.empty (p : Paint (view M ρ) A L φ)
    (d : ∀ t ⊆ L, ¬Two (view M ρ) t (view M ρ i) (view M ρ j)) :
    Report M A L φ i j L φ .empty ρ :=
  ⟨fun _ _ a => (nomatch a),fun _ => ⟨.refl _ _,p,d⟩⟩

theorem Two.nonzero {D : I → Col I K} {x y : Col I K} (o : Ordered D)
    (t : Two D w x y) (z : x = 0) : False := by
  obtain ⟨u,_,_,h,_⟩ := t.solve o 0 1 0
  rw [z,Col.eval_zero] at h
  exact zero_ne_one h

theorem Report.left (p : Paint (view M ρ) A L φ) (u : i ∈ L)
    (n : i ∉ A) (m : j ∈ A) :
    Report M A L φ i j (L.erase i) φ (.lift A (M j) (.say (M i).e)) ρ := by
  have v := p.special _ u n
  refine ⟨Sharp.direct p.toBase v.unreachable (p.active _ m) (fun _ _ => v.2 _),?_⟩
  intro e
  obtain ⟨d,k⟩ := p.toBase.delete (mem_sdiff.mpr ⟨u,n⟩) e
  exact ⟨d,p.trim d.sub k,fun _ _ z => z.nonzero p.upper (d.gone i u (notMem_erase _ _))⟩

end FastLDMI.Arms.Dag
