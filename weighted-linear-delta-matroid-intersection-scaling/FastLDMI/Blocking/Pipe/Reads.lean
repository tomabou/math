import FastLDMI.Blocking.Pipe.Decode

/-! Every uncached read in the decoder is of a distinct selected
position. Overwritten paths make no contribution to this bound. -/

namespace FastLDMI.Blocking.Route.Pipe
open LDMI Finset Matrix Arms.Dag
open scoped symmDiff Matrix
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {S L P Q W U C : Finset I} {A : I → I → K} {x y z w ρ : I → K}
    {i j k a b s t q : I}
variable {D : I → I → K}
variable {B : I → I → K} {u v : I → K}
variable {T H R E V M N : Finset I} {f g p r c d : I → K}

variable {cl : I → Finset I} {plan : Plan I K}

omit [Fintype I] in
theorem Expansion.decode (o : Tri A) (d : Partition A S L cl)
    (f : Expansion A S cl plan P) (k : Covers cl plan)
    (a : Fits A S L plan) (e : Sealed cl R) :
    ∃ n ≤ (P \ R).card, Decode A S cl plan R (P \ R) n := by
  induction f generalizing R with
  | base => exact ⟨0,Nat.zero_le _,.base⟩
  | @add i plan P _ _ ih =>
    cases a with
    | add _ b =>
      obtain ⟨n,j,t⟩ := ih k b e
      refine ⟨n,j.trans (card_le_card (sdiff_subset_sdiff (subset_insert i P) Subset.rfl)),?_⟩
      rw [show insert i P \ R = P \ R ∪ ({i} \ R) by ext;simp;tauto]
      exact .add t
  | @put U H x plan P T _ q ih =>
    cases a with
    | put v _ b =>
      have l := (q.sub o).trans inter_subset_left
      by_cases u : whole cl U ⊆ R
      · obtain ⟨n,j,t⟩ := ih k.2 b e
        have g : (P \ whole cl U ∪ T) \ R = P \ R := by
          ext i
          simp only [mem_sdiff,mem_union]
          have m : i ∈ T → i ∈ whole cl U := fun h => l h
          have p : i ∈ whole cl U → i ∈ R := fun h => u h
          tauto
        rw [g]
        exact ⟨n,j,.skip u t⟩
      have r := (d.split v.sub k.1 e).resolve_left u
      obtain ⟨n,j,t⟩ := ih k.2 b (d.seal v.sub e)
      have g : (P \ whole cl U ∪ T) \ R = P \ (R ∪ whole cl U) ∪ T := by
        ext i
        simp only [mem_sdiff,mem_union]
        have m : i ∈ T → i ∉ R := fun h => disjoint_left.mp r (l h)
        tauto
      rw [g]
      have sep : Disjoint (P \ (R ∪ whole cl U)) T :=
        disjoint_left.mpr fun _ h m => (mem_sdiff.mp h).2 (mem_union_right _ (l m))
      exact ⟨n + T.card,by rw [card_union_of_disjoint sep];exact Nat.add_le_add_right j _,
        .fetch u q t⟩

theorem Won.decode (h : Guide A S L) (d : Partition A S L cl)
    (k : Covers cl plan) (u : Won A S L x y R plan) :
    ∃ P, ∃ n ≤ P.card, Decode A S cl plan ∅ P n ∧ Prize A S L x y P R := by
  obtain ⟨P,f,b⟩ := u.actual cl d k
  have m := f.decode h.upper d k u.fits
    (show Sealed cl ∅ from fun _ n => (notMem_empty _ n).elim)
  rw [sdiff_empty] at m
  obtain ⟨n,r,s⟩ := m
  exact ⟨P,n,r,s,b⟩

end
end FastLDMI.Blocking.Route.Pipe
