import NR15.Tier.TbFire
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

theorem Checks.holds (w : Checks σ color h k p α B c t₀ u)
    (q : Handle R color h σ) (s₀ : Scene R B c p α) (v : Core g color h)
    (a : g.point h = h) (e : g.point k = h) (r : Graded B color Bool.not)
    (z : g.active k) (j : Protected g B c p α d₀ fire)
    (l : current u t₀ ≠ 0) (n : credit u t₀ ≠ 0) :
    Holds fire (credit u t₀ - 2*d₀) := by
  cases w with
  | white x y b f d =>
    have m : g.vec k = axis F k := by
      rw [Guide.vec,q.retain s₀ v a e,flash,q.zero r x,ite_self,zero_smul,sub_zero]
    rw [f]
    exact j.down z (by rw [m,dot_axis,← d];exact l)
  | usual x y b f d =>
    rw [f] at n ⊢
    exact q.limit s₀ v a j e z (d ▸ l) (sub_ne_zero.mp n)

structure Timed (u : Moment F) (t d : ℕ) (fire : Prop) : Prop where
  start : u.1 ≤ t
  bound : ∀ n, t < n → n ≤ t+d → signal u n → n = t+d ∧ fire
  move : used u (t+d) = used u t + payment u t

theorem Checks.continues (w : Checks σ color h k p α B c t₀ u)
    (q : Handle R color h σ) (s₀ : Scene R B c p α) (v : Core g color h)
    (a : g.point h = h) (e : g.point k = h) (r : Graded B color Bool.not)
    (z : g.active k) (j : Protected g B c p α d₀ fire) (p₀ : 0 < d₀) :
    Timed u t₀ d₀ fire := by
  have h := w.holds q s₀ v a e r z j
  refine ⟨w.earlier,?_,pending w.earlier p₀ (fun l y => sub_nonneg.mp (h l y).1)⟩
  intro n b f d
  have c : used u t₀ = 0 := ite_eq_right (fun y => (ne_of_lt (y.2.2.trans b)) d.2)
  have g : current u t₀ ≠ 0 := by rw [current,c,sub_zero];exact d.1.1
  have m := ((announcement (w.earlier.trans b.le)).mp d).2
  have k : credit u t₀ = 2*((n:ℤ)-t₀) := by unfold credit at m ⊢;omega
  have y := h g (by omega)
  exact ⟨by have := y.1;omega,y.2 (by have := y.1;omega)⟩

theorem Timed.current_eq (w : Timed u t₀ d₀ fire) :
    current u (t₀+d₀) = current u t₀ - payment u t₀ := by
  rw [current,current,w.move]
  ring

theorem Timed.future (w : Timed u t₀ d₀ fire) (p₀ : 0 < d₀) :
    signal u (t₀+d₀) ↔ current u t₀ ≠ 0 ∧ credit u t₀ = 2*d₀ := by
  rw [announcement (w.start.trans (Nat.le_add_right ..))]
  by_cases y : credit u t₀ = 2*d₀
  · rw [w.current_eq]
    have p : payment u t₀ = 0 := ite_eq_right
      (fun q => (show credit u t₀ ≠ 0 by omega) ((announcement w.start).mp q.2).2)
    rw [p,sub_zero, and_iff_left y]
    have z : credit u (t₀+d₀) = 0 := by unfold credit at y ⊢;omega
    rw [and_iff_left z]
  have m : credit u (t₀+d₀) ≠ 0 := by unfold credit at y ⊢;omega
  exact iff_of_false (fun p => m p.2) (fun p => y p.2)

end NR15.Petal
