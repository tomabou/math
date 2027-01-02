import NR15.Tier.TbWatch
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

theorem payment_eq (w : u.1 ≤ t₀) (y : u.2.1 = false) :
    payment u t₀ = if credit u t₀ = 0 then current u t₀ else 0 := by
  by_cases e : signal u t₀
  · rw [payment,ite_eq_left ⟨y,e⟩,ite_eq_left ((announcement w).mp e).2]
    rw [current,used,ite_eq_right (fun x => (ne_of_lt x.2.2) e.2),sub_zero]
  rw [payment,ite_eq_right (fun z => e z.2)]
  split
  next d => exact (not_ne_iff.mp fun b => e ((announcement w).mpr ⟨b,d⟩)).symm
  rfl

theorem Checks.pay (w : Checks σ color h k p α B c t₀ u)
    (q : Handle R color h σ) (g₀ : Graded B color Bool.not) :
    payment u t₀ = flash σ B c p h k := by
  cases w with
  | white x y z a b =>
    simp [payment,y,flash,q.zero g₀ x]
  | usual x y z a b =>
    rw [payment_eq z y,a,b,flash]
    exact if_congr (by omega) rfl rfl

theorem Checks.blocked (w : Checks σ color h k p α B c t₀ u)
    (q : Handle R color h σ) (s₀ : Scene R B c p α) (v : Core g color h) :
    NR15.Petal.blocked u t₀ ↔ σ ≠ none ∧ D.c k ≠ 0 := by
  rw [NR15.Petal.blocked,announcement w.earlier]
  cases w with
  | white x y z a b =>
    have r : σ ≠ none := by rintro rfl;contradiction
    rw [and_iff_right y,and_iff_right r,a,b,s₀.source]
    split <;> simp_all only [ne_eq,not_true_eq_false,and_true,and_false]
  | usual x y z a b =>
    rw [y]
    cases q with
    | direct d => simp
    | through i j t _ _ d =>
      have g₀ : color k = true := by simpa [whiteGuard] using x
      obtain ⟨δ,h⟩ := v.mono
      have u : δ = false := (Handle.lit d).elim
        (fun w => (h i w).symm.trans t.fst) (fun w => (h j w).symm.trans t.snd)
      have r : D.c k = 0 := by
        by_contra n
        exact (by decide : true ≠ false) (g₀.symm.trans ((h k n).trans u))
      simp [r]

theorem Checks.armed (w : Checks σ color h k p α B c t₀ u)
    (q : Handle R color h σ) (s₀ : Scene R B c p α) (v : Core g color h)
    (a : g.point h = h) (e : g.point k = h) : ¬ NR15.Petal.blocked u t₀ := by
  rw [w.blocked q s₀ v]
  rintro ⟨y,z⟩
  cases q with
  | direct => contradiction
  | through i j t b n d => exact z (v.quiet a n e)

end NR15.Petal
