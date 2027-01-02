import NR15.Root.SingleFlag

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {ρ : I → ℕ}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}

variable {L M D : List (Gate I F)}


variable {A B : Cards I (Gate I F)} {R R' : Real I (Gate I F)}
    {Uₚ Vₚ : Cards I (PathList I F)} {Rₚ Dₚ : Real I (PathList I F)}


open DNS.Spine DNS

abbrev Block (I F : Type) := Cards I (Gate I F)
abbrev Stages (I F : Type) := List (Block I F)

def windows (K : Matrix I I F) : Stages I F → Cards I (PathList I F) → Block I F
  | [], _ => []
  | A::D, B => windows K D (zip (·++·) B (options K A)) ++ zip fold B A

def tables (K : Matrix I I F) (D : Stages I F) :=
  windows K D [skip I F]

inductive Placement (K : Matrix I I F) (h : I → I) (ρ : I → ℕ) :
    Finset I → Stages I F → Prop where
  | finish : Placement K h ρ ∅ []
  | step {T : Finset I} {l : Section I F} {R : Real I (Gate I F)}
      {A : Block I F} {D : Stages I F}
      (cert : l.Cert K h)
      (bundle : Bundle K h ρ l R A)
      (later : Later K l.W T)
      (free : Useful K h T l)
      (apart : Disjoint l.axes T)
      (rest : Placement K h ρ T D) :
      Placement K h ρ (l.axes ∪ T) (A::D)

variable {V : Stages I F}
theorem Placement.closed (a : Placement K h ρ T V) : AllOrNone h T := by
  induction a with
  | finish => simp [AllOrNone]
  | step c _ _ _ _ _ ih =>
    intro i m j t
    exact (mem_union.mp m).elim (fun v => mem_union_left _ (c.closed _ v _ t))
      (fun v => mem_union_right _ (ih _ v _ t))


theorem Placement.empty (a : Placement K h ρ T V) (t : T = ∅) : V = [] := by
  cases a with
  | finish => rfl
  | @step U j _ _ _ v _ _ _ _ _ =>
    have q := mem_union_left U v.atPin
    rw [t] at q
    exact (notMem_empty _ q).elim

theorem Placement.readout (s : Stars K h) (a : Placement K h ρ T V)
    (b : Front K h ρ S T Rₚ Uₚ L)
    (c : S ∪ T = univ) (e : Saturated K h f) :
    Readout K h ρ f T (windows K V Uₚ) := by
  induction a generalizing S Rₚ Uₚ L with
  | finish => exact read_zero .. 
  | @step T l R A D m v p n u a ih =>
    have d := v.post s m u p
    rw [← union_assoc] at c
    refine Readout.next ?_ b d c (fun _ t => v.ready s m u p a.closed n b e t)
    by_cases z : l.axes = univ
    · have t : T = ∅ := eq_empty_iff_forall_notMem.mpr fun i m =>
        disjoint_left.mp u (z.symm ▸ mem_univ _) m
      rw [a.empty t,t]
      exact read_zero ..
    exact ih (b.add s d z u) c

theorem Placement.normal (s : Stars K h) (a : Placement K h ρ univ V)
    (e : Saturated K h f) :
    Normal K h univ f ρ ((tables K V).map (rename (deliver f))) :=
  (a.readout s (Front.initial K h ρ) (empty_union _) e).normal s

theorem OrderedParts.place {L : List (Section I F)} {n : ℕ}
    (a : OrderedParts K h n T L ∅)
    (m : ∀ l ∈ L, Small n h l → l.Cert K h →
      ∃ R A, Bundle K h ρ l R A) :
    ∃ V, Placement K h ρ T V := by
  induction L generalizing T with
  | nil =>
    cases a
    exact ⟨[],.finish⟩
  | cons b L ih =>
    cases a with
    | cons v t y z k a =>
      obtain ⟨R,A,e⟩ := m _ List.mem_cons_self y v
      obtain ⟨V,w⟩ := ih a (fun _ p => m _ (.tail _ p))
      have u := Placement.step v e k z disjoint_sdiff w
      rw [union_sdiff_of_subset t] at u
      exact ⟨_,u⟩

end NR15.Root.Flag
