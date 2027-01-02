import NR15.Root.Client

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  {f g c d a b x y z w p q : I → F} {r s t : F} {i j : I}
  {S T Q U : Finset I}


variable {α β γ : Type} {ρ : I → ℕ}
  {P : Tests α} {R : Real I α} {A L : Cards I α}
  {P' : Tests β} {R' : Real I β} {B M : Cards I β}
  {Y : Tests γ} {op : α → β → γ}
  {p : γ → Prop} {v : Item I α} {w : Item I β} {u : Item I γ}


def join (op : α → β → γ) (w : Item I β) (v : Item I α) : Item I γ :=
  (op v.1 w.1,v.2 ∪ w.2)
def zip (op : α → β → γ) (A : Cards I α) (B : Cards I β) : Cards I γ :=
  B.flatMap fun w => A.map (join op w)
def pairs (op : α → β → γ) (R : Real I α) (R' : Real I β) : Real I γ :=
  fun S z => ∃ X Y x y, R X x ∧ R' Y y ∧ S = X ∪ Y ∧ z = op x y
def applyR (op : α → β → γ) (p : γ → Prop) (y : β) (x : α) := p (op x y)
def applyL (op : α → β → γ) (p : γ → Prop) (x : α) (y : β) := p (op x y)

theorem zip_lost (m : Fail p (zip op A B)) (w : Item I β) (n : w ∈ B) :
    Fail (applyR op p w.1) A := by
  intro v g
  exact m _ (List.mem_flatMap.mpr ⟨w,n,List.mem_map.mpr ⟨v,g,rfl⟩⟩)

theorem fail_app {D E : Cards I γ} (m : Fail p (D++E)) : Fail p D ∧ Fail p E :=
  ⟨fun _ h => m _ (List.mem_append_left _ h),fun _ h => m _ (List.mem_append_right _ h)⟩

theorem ends {H' : Cards I γ} (m : Flagged p (zip op A B) H' u) :
    ∃ L v M w, (∃ D, B = M ++ w :: D) ∧
      Fail p (zip op A M) ∧ Flagged (applyR op p w.1) A L v ∧ u = join op w v := by
  obtain ⟨⟨D,g⟩,t,k⟩ := m
  induction B generalizing H' with
  | nil => simp [zip] at g
  | cons w B ih =>
    rw [zip,List.flatMap_cons] at g
    rcases List.append_eq_append_iff.mp g with ⟨C,a,b⟩|⟨C,a,b⟩
    · obtain ⟨L,v,M,w',⟨D',h⟩,d,y,e⟩ := ih (H':=C) b (fail_app (a ▸ t)).2
      refine ⟨L,v,w::M,w',⟨D',by rw [h]; rfl⟩,?_,y,e⟩
      have j := (fail_app (show Fail p (_++C) from a ▸ t)).1
      intro z r
      rw [zip,List.flatMap_cons] at r
      exact (List.mem_append.mp r).elim (j z) (d z)
    · cases C with
      | nil =>
        simp at a
        subst H'
        obtain ⟨L,v,M,w',⟨D',h⟩,d,y,e⟩ := ih (H':=[]) b.symm (by simp [Fail])
        refine ⟨L,v,w::M,w',⟨D',by rw [h]; rfl⟩,?_,y,e⟩
        intro z r
        rw [zip,List.flatMap_cons] at r
        exact (List.mem_append.mp r).elim (t z) (d z)
      | cons z C =>
        obtain ⟨L,N,s,e,f⟩ := List.map_eq_append_iff.mp a
        cases N with
        | nil => simp at f
        | cons v N =>
          simp only [List.map_cons,List.cons.injEq] at f
          simp only [List.cons_append,List.cons.injEq] at b
          refine ⟨L,v,[],w,⟨B,rfl⟩,by simp [Fail,zip],⟨⟨N,s⟩,?_,?_⟩,?_⟩
          · intro v q
            exact t _ (e ▸ List.mem_map.mpr ⟨v,q,rfl⟩)
          · change p (join op w v).1
            rwa [f.1,← b.1]
          exact b.1.trans f.1.symm

end NR15.Root.Flag
