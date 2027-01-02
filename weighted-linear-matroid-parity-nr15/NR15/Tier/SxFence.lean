import NR15.Tier.SxLive
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}


def Carrier (R : Hubs D H) (r : H) := ∃ i, R.ofAxis i = r ∧ D.c i ≠ 0

def district (R : Hubs D H) (r : H) : Option H := if Carrier R r then some r else none

def districtSpace (R : Hubs D H) (v : I → F) (l : Option H) (x : I → F) :=
  R.On (district R) l x ∧ (if l = none then v else D.c) ⬝ᵥ x = 0

theorem from_some (x₁ : districtSpace R v (some r) x) (w : x i ≠ 0) :
    Carrier R r ∧ R.ofAxis i = r := by
  have y : district R (R.ofAxis i) = some r := Classical.byContradiction fun a => w (x₁.1 i a)
  unfold district at y
  split at y
  next c =>
    have e := Option.some.inj y
    exact ⟨e ▸ c,e⟩
  contradiction

theorem from_none (x₁ : districtSpace R v none x) (w : x i ≠ 0) :
    ¬Carrier R (R.ofAxis i) := by
  intro d
  exact w (x₁.1 i (by rw [district,ite_eq_left d];simp))

theorem district_source (l : Option H) (x₁ : districtSpace R v l x) :
    D.c ⬝ᵥ x = 0 := by
  cases l with
  | some r => simpa using x₁.2
  | none =>
    apply sum_eq_zero
    intro i _
    by_cases w : x i = 0
    · rw [w,mul_zero]
    rw [show D.c i = 0 from Classical.byContradiction fun d => from_none x₁ w ⟨_,rfl,d⟩,zero_mul]

def fence (v : I → F)
    (q : ∀ r, ∀ x, districtSpace R v none x → ∀ y, districtSpace R v (some r) y →
      x ⬝ᵥ D.B *ᵥ y = 0)
    (c : ∀ r, ∀ x, districtSpace R v (some r) x →
      ∀ s, ∀ y, districtSpace R v (some s) y → x ⬝ᵥ D.B *ᵥ y = 0) :
    R.Envelope (Option H) :=
  R.envelope (district R) (fun _ => True) (districtSpace R v)
    (fun l _ => district_source l)
    (by
      intro l _ k n x a y b
      cases l <;> cases k
      · contradiction
      · exact q _ _ a _ b
      · rw [D.form.skew,q _ _ b _ a,neg_zero]
      exact c _ _ a _ _ b)
    (fun l _ => .inl ⟨_,fun _ a b => ⟨a,b⟩⟩)
    (fun _ n => (n trivial).elim)

theorem fenced (w : ¬Carrier R (R.ofAxis h)) (p : v h ≠ 0)
    (q : ∀ r, ∀ x, districtSpace R v none x → ∀ y, districtSpace R v (some r) y →
      x ⬝ᵥ D.B *ᵥ y = 0)
    (c : ∀ r, ∀ x, districtSpace R v (some r) x →
      ∀ s, ∀ y, districtSpace R v (some s) y → x ⬝ᵥ D.B *ᵥ y = 0) :
    axis F h ∉ R.W univ D.c := by
  letI : Fintype H := Fintype.ofSurjective R.ofAxis (fun r => ⟨R.hub r,R.own _⟩)
  let z := fun i => if Carrier R (R.ofAxis i) then 0 else v i
  intro a
  have l : z ⬝ᵥ axis F h = 0 := by
    apply (fence v q c).test a
    intro k _ x y
    change districtSpace R v k x at y
    cases k with
    | none =>
      have u : v ⬝ᵥ x = 0 := by simpa using y.2
      rw [← u]
      apply sum_congr rfl
      intro i _
      by_cases d : x i = 0
      · simp [d]
      simp [z,from_none y d]
    | some k =>
      apply sum_eq_zero
      intro i _
      by_cases d : x i = 0
      · rw [d,mul_zero]
      obtain ⟨u,r⟩ := from_some y d
      simp [z,r,u]
  rw [dot_axis,show z h = v h from ite_eq_right w] at l
  exact p l

end NR15.Petal
