import NR15.Root.Product

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


variable {α β γ : Type} {ρ : I → ℕ}
  {P : Tests α} {R : Real I α} {A L : Cards I α}
  {P' : Tests β} {R' : Real I β} {B M : Cards I β}
  {Y : Tests γ} {op : α → β → γ}
  {p : γ → Prop} {v : Item I α} {w : Item I β} {u : Item I γ}


theorem dealer
    (skip : ∀ p, P p → Fail p A → ∀ S, ¬Pass R p S)
    (found : ∀ p, P p → ∀ H v, Flagged p A H v → Pass R p v.2)
    (stable : ∀ p, P p → ∀ H v, Flagged p A H v →
      ∀ q, P q → Fail q H → ∀ S, Weak h ρ v.2 S → Pass R q S → S = v.2 ∧ q v.1) :
    Dealer h ρ R P A :=
  ⟨⟨skip,found,fun p b H v y S t m => (stable p b H v y p b y.2.1 S t m).1⟩,stable⟩

def rename (f : α → β) (v : Item I α) : Item I β := (f v.1,v.2)
def ren (f : α → β) (R : Real I α) : Real I β :=
  fun X y => ∃ x, R X x ∧ y = f x

variable {f : α → β} {q : β → Prop}

theorem fail_map (e : Fail q (A.map (rename f))) : Fail (q ∘ f) A :=
  fun v m => e _ (List.mem_map.mpr ⟨v,m,rfl⟩)

theorem flag_map (e : Flagged q (A.map (rename f)) M w) :
    ∃ L v, Flagged (q ∘ f) A L v ∧ M = L.map (rename f) ∧ w = rename f v := by
  obtain ⟨⟨D,h⟩,m,r⟩ := e
  obtain ⟨L,B,s,a,b⟩ := List.map_eq_append_iff.mp h
  cases B with
  | nil => simp at b
  | cons v B =>
    simp only [List.map_cons,List.cons.injEq] at b
    subst M
    rw [← b.1] at r
    exact ⟨L,v,⟨⟨B,s⟩,fail_map m,r⟩,rfl,b.1.symm⟩

theorem Dealer.rename (e : Dealer h ρ R P A)
    (f : α → β) (m : ∀ q, P' q → P (q ∘ f)) :
    Dealer h ρ (ren f R) P' (A.map (rename f)) := by
  apply dealer
  · rintro q t g X ⟨_,⟨x,l,rfl⟩,k⟩
    exact e.failed _ (m q t) (fail_map g) _ ⟨x,l,k⟩
  · intro q t M w g
    obtain ⟨L,v,b,rfl,rfl⟩ := flag_map g
    obtain ⟨x,y,z⟩ := e.found _ (m q t) _ _ b
    exact ⟨f x,⟨x,y,rfl⟩,z⟩
  intro q t M w g a b z X y h₁
  obtain ⟨L,v,c,rfl,rfl⟩ := flag_map g
  obtain ⟨_,⟨x,h₂,rfl⟩,h₃⟩ := h₁
  exact e.stable _ (m q t) _ _ c _ (m a b) (fail_map z) _ y ⟨x,h₂,h₃⟩

theorem split_flag {p : α → Prop} {B H : Cards I α}
    (e : Flagged p (A ++ B) H v) :
    Flagged p A H v ∨ ∃ L, H = A ++ L ∧ Fail p A ∧ Flagged p B L v := by
  obtain ⟨⟨D,t⟩,u,b⟩ := e
  rcases List.append_eq_append_iff.mp t with ⟨L,y,m⟩|⟨L,y,m⟩
  · subst H
    exact .inr ⟨L,rfl,(fail_app u).1,⟨D,m⟩,(fail_app u).2,b⟩
  cases L with
  | nil =>
    rw [List.append_nil] at y
    subst H
    exact .inr ⟨[],(List.append_nil _).symm,u,⟨D,m.symm⟩,by simp [Fail],b⟩
  | cons w L =>
    simp only [List.cons_append,List.cons.injEq] at m
    exact .inl ⟨⟨L,by rw [m.1]; exact y⟩,u,b⟩

end NR15.Root.Flag
