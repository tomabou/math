import NR15.Root.Canonical
import NR15.Root.Observation

/-! A nonempty collection at a root with unique neutral choice has
pure degree two. Its free arm is confined to one price and colour. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Tags
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open scoped symmDiff
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}
  {a b : ℤ} {x y : Ext F (Fin n → F)}


theorem constant {k : H} {v : Mem ℤ} (inside : R.NoInside D.B)
    (e : y ∈ Submodule.span F (virtuals R k)) :
    (matrixForm (trimmed D v).form).C y = y := by
  induction e using Submodule.span_induction with
  | zero => rw [map_zero]
  | add u w _ _ l r => rw [map_add,l,r]
  | smul r u _ l => rw [map_smul,l]
  | mem y m =>
    rcases m with (rfl|⟨j,_,rfl⟩)
    · exact Form.one _
    rw [bothEnds,basisElt,basisElt,Form.two,matrix_at,trim_at,inside (R.tip j) (R.hub (R.tag j)) (R.own _).symm,
      ite_self,map_zero,add_zero]

section
variable (q : Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P f m g)
  (t : Exact C τ (Sum.inl : Fin p → Ordinary.Name p S) (pairFee J w) R (fun i => z.2 i.val) P (others R f) Q)
include q c t

theorem nonempty (initial : NoNeutral A w L J S) {i : ↥(others R f)}
    (ne : K ≠ ∅) (v : Q i.val K a b x y) : vac y = 0 := by
  by_contra hy
  have use : Use Q (others R f) (J ∆ (J ∆ K)) a b x y := by
    simpa using Use.take i.property v (.empty (others R f \ {i.val}))
  have empty : axes m g S = ∅ := by
    ext k
    simp [member]
  have e : testAxes (matrixForm (trimmed D z.1.1.2).form) (axes m g S) y ≠ 0 := by
    have mem : y ∈ Submodule.span F (virtuals R i.val) := by
      rw [← ((c.stack.saved.shape paint_odd).real _).span]
      exact Submodule.subset_span ⟨a,b,x,Real t.forgetful v⟩
    change vac ((matrixForm (trimmed D z.1.1.2).form).C (fixedAxes F (axes m g S) * y)) ≠ 0
    rw [empty,fixedAxes,toList_empty,word,one_mul,constant c.stack.clean mem]
    exact hy
  have eq := initial _ ((correct q c t (Subset.refl S) use).mp e)
  exact ne (by simpa using congrArg (fun K => J ∆ K) eq)

end

abbrev Pillar (R : Hubs D H) (f : Fin n → Prop) := ↥(others R f)
def base (R : Hubs D H) (f : Fin n → Prop) (i : Pillar R f) := R.hub i.val

def arm (R : Hubs D H) (f : Fin n → Prop)
    (raw : Pillar R f → Selection p → Channel F (Fin n)) (i : Pillar R f) :=
  response (coord F (base R f i)) ∘ raw i

structure Pure (R : Hubs D H) (f : Fin n → Prop)
    (price paint : Fin n → ℤ) (fee : Fin p → ℤ)
    (O : Fin p → Pillar R f) (raw : Pillar R f → Selection p → Channel F (Fin n)) : Prop where
  outside : ∀ i J, (∃ j ∈ J, O j ≠ i) → raw i J = 0
  blank : ∀ i, raw i ∅ = 1
  wedge : ∀ i J, J ≠ ∅ → raw i J = basisElt F (base R f i) * gen F (arm R f raw i J)
  free : ∀ i J k, arm R f raw i J k ≠ 0 → k ≠ base R f i ∧ R.ofAxis k = i.val
  color : ∀ i J, ∃ z, ∀ k, arm R f raw i J k ≠ 0 →
    price (base R f i) + price k = ∑ j ∈ J, fee j ∧ paint k = z
  span : ∀ i, Submodule.span F (Set.range (raw i)) = Submodule.span F (virtuals R i.val)

abbrev position (q : Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P f m g)
    (j : Fin p) : Pillar R f :=
  ⟨Drain.pos R τ (Sum.inl : Fin p → Ordinary.Name p S) j,q.not_private c j⟩

section
variable (q : Source A w J S τ C s z) (c : Branched.Chart A w J S L z R P f m g)
  (t : Exact C τ (Sum.inl : Fin p → Ordinary.Name p S) (pairFee J w) R (fun i => z.2 i.val) P (others R f) Q)
  {raw : Pillar R f → Selection p → Channel F (Fin n)}
  (v : Canonical Q P (position q c) raw)
include q c t v

theorem pure (initial : NoNeutral A w L J S) :
    Pure R f (evalAt n z.1.1.2) (Front.paint n (start z 0).1.1)
      (pairFee J w) (position q c) raw := by
  classical
  have shape := c.stack.saved.shape paint_odd
  have witness (i : Pillar R f) (K : Selection p) (h : raw i K ≠ 0) :
      Value Q i.val K (raw i K) := by
    apply v.local_on
    exact fun j m => by_contra (fun e => h (v.outside _ _ ⟨j,m,e⟩))
  have nz (i : Pillar R f) (K : Selection p) (k) (e : arm R f raw i K k ≠ 0) :
      raw i K ≠ 0 := by
    intro z
    exact e (by simp [arm,z])
  refine ⟨v.outside,v.blank,?_,?_,?_,v.span shape⟩
  · intro i K h
    have rs := v.form shape i K
    have vacu : vac (raw i K) = 0 := by
      by_cases z : raw i K = 0
      · rw [z,map_zero]
      obtain ⟨a,b,x,r⟩ := witness i K z
      exact nonempty q c t initial h r
    rw [focus_def,vacu,zero_smul,zero_add] at rs
    exact rs.symm
  · intro i K k e
    obtain ⟨a,b,x,r⟩ := witness i K (nz i K k e)
    refine ⟨?_,confined (realizes shape i.val) (Real t.forgetful r) e⟩
    rintro rfl
    exact e (response_zero _)
  intro i K
  by_cases h : raw i K = 0
  · exact ⟨0,fun k e => False.elim (nz i K k e h)⟩
  obtain ⟨a,b,x,r⟩ := witness i K h
  refine ⟨b - Front.paint n (start z 0).1.1 (base R f i),?_⟩
  intro k e
  obtain ⟨j,d⟩ := ((shape.real _).bound (Real t.forgetful r)).1.read_pair (base R f i) k e
  exact ⟨j.trans (t.account.price _ i.property r).2,by omega⟩

end
end NR15.Root.Tags
