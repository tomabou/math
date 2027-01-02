import NR15.Tier.TbUntil
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR15.Solo
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}
variable {G M : Matrix I I F} {z y : I → F}
variable {A : ArrayIn F} {s : State F} {r₁ : Arc F} {m : Mode F} {n : ℕ}
variable {V L : Type} [Fintype V] {D' : Family F I V} {R' : Hubs D' L}
  {p' : I → ℤ} {α' : ℤ} {s' : State F}
variable {u₀ t₀ : ℕ}
variable {u : Moment F}

theorem Checks.reaches (w : Checks σ color h k p α B c t₀ u)
    (v : Timed u t₀ d₀ fire) (y : 0 < d₀)
    (q : Handle R color h σ) (r : Graded B color Bool.not)
    (z : Reaches σ B c p h k d₀) : signal u (t₀+d₀) := by
  rw [v.future y]
  cases w with
  | white x => exact (z.1 (q.zero r x)).elim
  | usual x t b l m => exact ⟨m.symm ▸ z.1,l.trans z.2⟩

theorem Checks.source (w : Checks σ color h k p α B c t₀ u)
    (v : Timed u t₀ d₀ fire) (y : 0 < d₀)
    (q : Handle R color h σ) (s₀ : Scene R B c p α) (m : ∃ d, MonoRow color d c)
    (a : Core g color h) (e : g.point h = h) (b : g.point k = h)
    (d : k ≠ h) (l : c ⬝ᵥ g.vec k ≠ 0) (z : α+p k = 2*d₀) :
    signal u (t₀+d₀) := by
  rw [v.future y]
  rw [Guide.vec,q.retain s₀ a e b,b,dotProduct_sub,dotProduct_smul,dot_axis,dot_axis,
    smul_eq_mul] at l
  have black : σ ≠ none → c h = 0 := by
    intro n
    cases q with
    | direct => contradiction
    | through i j t b w y =>
      obtain ⟨δ,v⟩ := m
      obtain ⟨l₁,r₁,d₁⟩ : ∃ i, color i = false ∧ c i ≠ 0 := by
        rcases Handle.lit y with h|h
        · exact ⟨i,t.fst,by intro z;apply h;simp [s₀.source,z]⟩
        exact ⟨j,t.snd,by intro z;apply h;simp [s₀.source,z]⟩
      by_contra h₀
      have f := (v _ h₀).trans (v _ d₁).symm
      simp [b,r₁] at f
  cases w with
  | white x t i u f =>
    have n : σ ≠ none := by rintro rfl; contradiction
    rw [black n,mul_zero,sub_zero] at l
    exact ⟨f.symm ▸ l,u.trans z⟩
  | usual x t i u f =>
    have m₀ : σ = none := by
      by_contra n
      rw [black n,mul_zero,sub_zero] at l
      exact l (q.black x n s₀ m)
    subst σ
    have r := (lift_measure s₀ q.ne)
    rw [excess] at r
    have x₀ : p h ≠ p k := by have := r.1;omega
    rw [flash,ite_eq_right x₀,zero_mul,sub_zero] at l
    rw [f,factor,ite_eq_right d]
    exact ⟨div_ne_zero l r.2.2,u.trans (by have := r.1;omega)⟩

end NR15.Petal
