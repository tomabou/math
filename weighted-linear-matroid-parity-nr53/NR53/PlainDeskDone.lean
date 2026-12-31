import NR53.BendNoticeEntry

/-! An issued axis with no incoming notice has no correction, pressure or conflict. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Skew.Hubs.Delayed
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} {R : Hubs D H} {E : R.Resolution}
  {M N : Table F H I} {i j : I} {k l a : H} {x : I → F}
  {A : Set I} {P d : I → Prop} {t r : ℕ} {u v w : Desk F H I}
variable {B : Set I}

def plain (u : Desk F H I) (i : I) : Desk F H I :=
  ⟨u.M,u.L.add i (axis F i),Function.update u.order i u.next,u.next+1⟩

theorem quiet_entry (b : Competent E u) (p : R.permits u.M i)
    (z : ¬Heard D u.L u.order i) : (u.M (R.ofAxis i)).entry i = 0 :=
  by_contra fun e => z ⟨_,_,(b.1.parent _ p.1).issued,e⟩

theorem quiet_ray (b : Competent E u) (p : R.permits u.M i)
    (z : ¬Heard D u.L u.order i) : R.ray u.M i = axis F i := by
  simp [Hubs.ray,Cell.fix,quiet_entry b p z]

theorem quiet_trigger (b : Competent E u) (p : R.permits u.M i) (c : ¬u.L.used i)
    (z : ¬Heard D u.L u.order i) :
    ¬trigger R u.M (u.L.add i (axis F i)) i := by
  rintro (⟨j,⟨h,m⟩,r⟩|t)
  · rcases h with rfl|l
    · exact r rfl
    rw [u.L.same c l] at m
    have y : (u.L.add i (axis F i)).v i = axis F i := by simp [Posted.add]
    rw [y,D.form.skew,neg_ne_zero,axis_dot] at m
    exact z ⟨_,_,.inr ⟨j,l,rfl,rfl⟩,m⟩
  exact t (quiet_entry b p z)

theorem quiet_move (b : Competent E u) (e : i ∈ A) (p : R.permits u.M i) (c : ¬u.L.used i)
    (z : ¬Heard D u.L u.order i) : Move R A P u (plain u i) := by
  obtain ⟨a,l⟩ := keep_exists R u.M (u.L.add i (R.ray u.M i)) i
  have k : ¬Pressure D R u.M u.L u.order i := by
    rintro ⟨m,y,t,_,h⟩
    exact z ⟨m,y,t,h⟩
  have s : u.addAt R i a = plain u i := by
    simp only [Desk.addAt,quiet_ray b p z,finish,ite_eq_right (quiet_trigger b p c z),plain]
  rw [← s]
  exact .issue e p c k l

/-! To close the new cut, it suffices that the only pending primary was i and that its column is zero at the sleeping parts. -/
def Waiting (R : Hubs D H) (A : Set I) (u : Desk F H I) (i : I) :=
  ∀ j ∈ A, R.permits u.M j → ¬u.L.used j → j = i

def Dormant (R : Hubs D H) (A : Set I) (u : Desk F H I) :=
  ∀ j ∈ A, ¬(u.M (R.ofAxis j)).live → ¬Heard D u.L u.order j

theorem finish_plain (c : ¬u.L.used i) (f : Waiting R A u i) (g : Dormant R A u)
    (h : ∀ j ∈ A, ¬(u.M (R.ofAxis j)).live → (D.B *ᵥ axis F i) j = 0) :
    (plain u i).Done R A := by
  constructor
  · intro j a p
    by_cases b : u.L.used j
    · exact .inr b
    exact .inl (f j a p b)
  intro j l t
  rintro ⟨z,y,⟨_,rfl⟩|⟨k,d,_,rfl⟩,e⟩
  · exact g _ l t ⟨_,_,.inl ⟨rfl,rfl⟩,e⟩
  rcases d with rfl|s
  · simp only [plain,Posted.add,Function.update_self,h _ l t,ne_eq,not_true_eq_false] at e
  have r : (plain u i).L.v k = u.L.v k := u.L.same c s
  rw [r] at e
  exact g _ l t ⟨_,_,.inr ⟨_,s,rfl,rfl⟩,e⟩

end NR53.Skew.Hubs.Delayed
