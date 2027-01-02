import NR53.OpenProof

/-! Canonical names for the children of a stored part. The name
of a child is its pivot coordinate, independent of other parts. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F] [Fintype I] [DecidableEq I]
  {a : I → G} {A B : Form F (I → F)} {c d z v : I → F}
  {x y : Ext F (I → F)}
variable {U V : Type} {D : Family F I U} {R : Hubs D H}
  {C : Family F I V} {S : Hubs C G} {f : H → G}

variable {P : H → FamilyOut F I} {Q : G → FamilyOut F I}
  {L : Set H} {T : Set G} {w b : ℤ}

omit [Fintype I] [DecidableEq I] in
theorem Join.relabel (u : Join P L w b x y) (m : ∀ i ∈ L, f i ∈ T)
    (inj : Set.InjOn f L) (same : ∀ i ∈ L, P i = Q (f i)) :
    Join Q T w b x y := by
  induction u generalizing T with
  | empty => exact .empty _
  | @take L i _ _ _ _ _ _ _ _ h g _ ih =>
    rw [same _ h] at g
    refine .take (m i h) g (ih ?_ (inj.mono Set.sdiff_subset) (fun j e => same _ e.1))
    intro j v
    exact ⟨m _ v.1,fun e => v.2 (inj v.1 h e)⟩

omit [Fintype I] [DecidableEq I] in
theorem Join.names {g : G → H}
    (m : ∀ i ∈ L, f i ∈ T ∧ g (f i) = i ∧ P i = Q (f i))
    (t : ∀ j ∈ T, g j ∈ L ∧ f (g j) = j) :
    Join P L = Join Q T := by
  funext w b x y
  apply propext
  constructor
  · intro e
    apply e.relabel (fun i h => (m i h).1) _ (fun i h => (m i h).2.2)
    intro i a j d p
    exact (m _ a).2.1.symm.trans ((congrArg g p).trans (m _ d).2.1)
  · intro e
    apply e.relabel (fun i h => (t i h).1)
    · intro i a j d p
      exact (t _ a).2.symm.trans ((congrArg f p).trans (t _ d).2)
    · intro j h
      rw [(m _ (t _ h).1).2.2,(t _ h).2]

def centers (k : I → I) (L : Set I) := {i | i ∈ L ∧ k i = i}

def home (R : Hubs D H) (i : I) := R.hub (R.ofAxis i)

theorem by_center (R : Hubs D H) (P : H → FamilyOut F I) (S : Set I)
    (h : ∀ i, R.ofAxis i ∈ L ↔ i ∈ S) :
    Join P L = Join (fun i => P (R.ofAxis i)) (centers (home R) S) := by
  apply Join.names (f := R.hub) (g := R.ofAxis)
  · intro k e
    exact ⟨⟨(h _).mp (by rwa [R.own]),by rw [home,R.own]⟩,R.own _,by rw [R.own]⟩
  · exact fun i a => ⟨(h i).mpr a.1,a.2⟩

theorem by_hub (R : Hubs D H) (k : H) :
    {i | R.ofAxis i = k} = {i | home R i = R.hub k} := by
  ext i
  change R.ofAxis i = k ↔ R.hub (R.ofAxis i) = R.hub k
  exact ⟨congrArg _,fun e => by simpa only [R.own] using congrArg R.ofAxis e⟩

end NR53.Wedge
