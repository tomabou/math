import NR15.Tier.OATape
/-! Strong induction step of the unsaturated adapter.
Only the head block and the already built suffix table are read. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

def Pick (S : Finset I) (ρ : I → ℕ) (i : I) (P : Routes I) : Option (I × Finset I) → Prop
  | none => ∀ j ∈ S, j ≠ i → P j = none
  | some (j,Y) => j ∈ S ∧ j ≠ i ∧ P j = some Y ∧
      ∀ k ∈ S, k ≠ i → P k ≠ none → ρ k ≤ ρ j

def Ready (K : Matrix I I F) (h : I → I) (T : Finset I) (f : I → F)
    (ρ : I → ℕ) (B : Sequence I F) (P : Routes I) :=
  ∃ ι, Tape K h T f ρ ι B P

variable {P R : Routes I}

theorem Tape.picked (q : Tape K h T f ρ ι B P)
    {d : Option (I × Finset I)} (m : Pick S ρ i P d) : Peak K h S T f ρ ι i d := by
  have k (j) (a : P j = none) : ∀ Y, ¬Ends K h T f j Y := by
    have v := q.next j
    rw [a] at v
    exact v
  cases d with
  | none => exact fun j y t => k j (m j y t)
  | some d =>
    obtain ⟨j,Y⟩ := d
    rw [Pick] at m
    exact ⟨m.1,m.2.1,m.2.2.1 ▸ q.next j,
      fun a b t z g => m.2.2.2 a b t fun x => k a x z g⟩

variable (s : Stars K h) (t : AllOrNone h T) (d : Disjoint S T)
  (q : Ready K h T f ρ B P)
include s t d q

theorem prepend_first (u : AllOrNone h S) (e : End S c (axis F i))
    (l : Later K (slice S c) T) (m : slice S c ⊆ Space K h Q f)
    (y : LexNormal K h S c ρ A) (w : Rows S A) (b : Update K (complete A (P i)) P R) :
    Ready K h (S ∪ T) f ρ (complete A (P i) ++ B) R := by
  obtain ⟨κ,a⟩ := q
  obtain ⟨ι,v⟩ := y
  obtain ⟨j,o,p,r,z⟩ := mergeOrder a.flag.order v.order t d.symm
  have x := a.change o r
  have h : Cut K h S T j := ⟨s,u,t,d,o,p⟩
  have g := first h l e (fun _ t => Space.orth s (m t)) (rebase v o z) (x.next i)
  exact ⟨j,x.attach d g (w.close_rows _) b⟩

theorem prepend_second (u : UnitStar h i S) (l : Later K {axis F i} T)
    (m : {axis F i} ⊆ Space K h Q f) (r : Ranked h ρ)
    {v : Option (I × Finset I)} (a : Pick S ρ i P v) (b : Update K (secondRow F i v) P R) :
    Ready K h (S ∪ T) f ρ (secondRow F i v ++ B) R := by
  obtain ⟨κ,y⟩ := q
  obtain ⟨j,o,p,t₁,_⟩ := mergeOrder y.flag.order y.flag.order t d.symm
  have x := y.change o t₁
  have h : Cut K h S T j := ⟨s,unit_closed u,t,d,o,p⟩
  have z : f i = 0 := by simpa using Space.orth s (m (Set.mem_singleton _))
  exact ⟨j,x.attach d (second h u l z r (x.picked a)) (Rows.one u.mem _) b⟩

end NR15.Tier.OA
