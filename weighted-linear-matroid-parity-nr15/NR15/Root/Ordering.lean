import NR15.Root.Spaces

/-! Repeatedly remove a reached group that has no response edge to any other remaining group. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Path
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset Classical
variable {F I H U : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {T : Finset U}
  {k l : H} {i j : I} {x y : I → F}

variable {G : Finset H}

structure Heads (E : R.Resolution) (G : Finset H) : Prop where
  bright : ∀ k ∈ G, ¬ E.dark k
  apart : ∀ k ∈ G, ∀ l ∈ G, E.together k l → k = l

def covers (E : R.Resolution) (G : Finset H) :=
  ∀ k, ¬ E.dark k → ∃ l ∈ G, E.together l k

theorem heads [Fintype H] (E : R.Resolution) : ∃ G, Heads E G ∧ covers E G := by
  have nil : Heads E ∅ := by constructor <;> simp
  obtain ⟨G,e,m⟩ := exists_max_image (univ.filter (Heads E)) Finset.card
    ⟨∅,mem_filter.mpr ⟨mem_univ _,nil⟩⟩
  have h := (mem_filter.mp e).2
  refine ⟨G,h,?_⟩
  intro k a
  by_contra! b
  have p : k ∉ G := fun z => b _ z (E.eqv.refl _)
  have t : Heads E (insert k G) := by
    constructor
    · intro l p
      rcases mem_insert.mp p with rfl|b
      · exact a
      exact h.bright _ b
    intro i u j v r
    rcases mem_insert.mp u with rfl|x <;> rcases mem_insert.mp v with rfl|y
    · rfl
    · exact False.elim (b _ y (E.eqv.symm r))
    · exact False.elim (b _ x r)
    exact h.apart _ x _ y r
  have l := m _ (mem_filter.mpr ⟨mem_univ _,t⟩)
  rw [card_insert_of_notMem p] at l
  omega

theorem Heads.sub (h : Heads E G) {L : Finset H} (t : L ⊆ G) : Heads E L :=
  ⟨fun _ e => h.bright _ (t e),fun _ e _ v => h.apart _ (t e) _ (t v)⟩

theorem Heads.none (h : Heads E G) (n : NeutralFree D.B R.ofAxis R.hub) :
    Forbid D.B (scope E) (fun _ => Choice R.ofAxis R.hub) G := by
  intro Y sub ne X p
  refine n _ (choices (fun i => (p i).2.1) ?_) ?_
  · intro a b i u j v e
    have r := mem_scope.mp ((p a).1 u)
    have s := mem_scope.mp ((p b).1 v)
    rw [e] at r
    exact Subtype.ext (h.apart _ (sub a.property) _ (sub b.property)
      (E.eqv.trans r (E.eqv.symm s)))
  obtain ⟨i,v⟩ := ne
  let b : ↥Y := ⟨i,v⟩
  obtain ⟨j,t⟩ := (p b).2.2
  exact ⟨j,mem_biUnion.mpr ⟨b,mem_univ _,t⟩⟩

theorem Heads.first (h : Heads E G) (n : NeutralFree D.B R.ofAxis R.hub)
    (q : R.NoInside D.B) (g : G.Nonempty) :
    ∃ i ∈ G, ∀ j ∈ G, ¬edge D.B (scope E) (space E) i j := by
  apply sink D.form (fun i _ => open_all n q _ _) _ (h.none n) g
  intro i u j v ne x y
  exact distinct (fun r => ne (h.apart _ u _ v r)) (h.bright _ v)

def ahead (E : R.Resolution) (i j : H) :=
  ∀ x, space E i x → ∀ k ∈ scope E j, D.B k ⬝ᵥ x = 0

theorem Heads.ordered (h : Heads E G) (n : NeutralFree D.B R.ofAxis R.hub)
    (q : R.NoInside D.B) :
    ∃ l : List H, l.Nodup ∧ l.toFinset = G ∧ l.Pairwise (ahead E) := by
  induction G using Finset.strongInductionOn
  rename_i G ih
  rcases G.eq_empty_or_nonempty with rfl|b
  · exact ⟨[],by simp⟩
  obtain ⟨i,t,e⟩ := h.first n q b
  obtain ⟨l,d,m,p⟩ := ih (G.erase i) (erase_ssubset t) (h.sub (erase_subset i G))
  refine ⟨i::l,List.nodup_cons.mpr ⟨?_,d⟩,by rw [List.toFinset_cons,m,insert_erase t],?_⟩
  · rw [← List.mem_toFinset,m]
    simp
  refine List.pairwise_cons.mpr ⟨?_,p⟩
  intro j u x v k w
  rw [← List.mem_toFinset,m] at u
  obtain ⟨ne,m⟩ := mem_erase.mp u
  by_contra z
  exact e _ m ⟨Ne.symm ne,k,w,x,v,z⟩

end NR15.Root.Path
