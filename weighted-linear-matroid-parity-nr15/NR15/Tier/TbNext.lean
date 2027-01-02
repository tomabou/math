import NR15.Tier.TbLater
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

theorem Checks.advance (w : Checks σ color h k p α K c t₀ u)
    (v : Timed u t₀ d₀ fire) (p₀ : p' k = p k - d₀) (p₁ : p' h = p h + d₀)
    (z : measure σ K c h ≠ 0) (b : k ≠ h)
    (q : Keeps σ M) (e : M h = axis F h)
    (d : M k = axis F k - payment u t₀ • axis F h) :
    Checks σ color h k p' (α-d₀) (twist M K) (M *ᵥ c) (t₀+d₀) u := by
  cases w with
  | white x y o a r =>
    refine .white x y (o.trans (Nat.le_add_right ..)) ?_ ?_
    · unfold credit at a ⊢;omega
    rw [v.current_eq,r,move_action d,payment,ite_eq_right (by simp [y]),zero_mul]
  | usual x y o a r =>
    refine .usual x y (o.trans (Nat.le_add_right ..)) ?_ ?_
    · unfold credit at a ⊢;omega
    rw [v.current_eq,r,q.adjust e d b z]

theorem Checks.early (w : Checks σ color h k p α B c t₀ u)
    (q : Handle R color h σ) (g₀ : Graded B color Bool.not) (s₀ : Scene R B c p α)
    (v : Core g color h) (e : g.point h = h) (a : g.point k = h) :
    signal u t₀ ↔ g.coeff k ≠ 0 := by
  rw [q.retain s₀ v e a,← w.pay q g₀]
  have n := w.armed q s₀ v e a
  constructor
  · intro h₀
    have y : u.2.1 = false := Bool.eq_false_iff.mpr (fun x => n ⟨x,h₀⟩)
    rw [payment,ite_eq_left ⟨y,h₀⟩]
    exact h₀.1.1
  rw [payment]
  split
  · next b => exact fun _ => b.2
  exact fun h => (h rfl).elim

theorem Checks.now (w : Checks σ color h k p α B c t₀ u)
    (q : Handle R color h σ) (g₀ : Graded B color Bool.not) (s₀ : Scene R B c p α)
    (v : Core g color h) (e : g.point h = h) (a : g.point k = h) :
    g.coeff k = payment u t₀ := (q.retain s₀ v e a).trans (w.pay q g₀).symm

theorem watch_change (z : whiteGuard σ color k = true ∨ σ = none)
    (a : p k = p' k) (e : p h = p' h) (b : c k = w k) (d : c h = w h) :
    watch σ color h k p α B c t₀ = watch σ color h k p' α K w t₀ := by
  rcases z with y|rfl
  · simp [watch,y,a,b]
  simp [watch,whiteGuard,a,e,factor,measure,b,d]

theorem Checks.joined (v : color k = false)
    (e : p k = p' k) (a : p h = p' h) (b : c k = w k) (d : c h = w h) :
    Checks σ color h k p α B c t₀ (watch σ color h k p' α K w t₀) := by
  rw [← watch_change (B:=B) (p:=p) (c:=c) (k:=k) (h:=h)
    (by cases σ <;> simp [whiteGuard,v]) e a b d]
  exact check_now

end NR15.Petal
