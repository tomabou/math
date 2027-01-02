import NR15.Tier.TbMoment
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

def whiteGuard (σ : Option (I × I)) (color : I → Bool) (k : I) :=
  σ.isSome && !color k

def watch (σ : Option (I × I)) (color : I → Bool) (h k : I)
    (p : I → ℤ) (α : ℤ) (B : Matrix I I F) (c : I → F) (t : ℕ) : Moment F :=
  if whiteGuard σ color k then (t,true,α+p k,c k)
  else (t,false,p k-p h,factor σ B c h k)

inductive Checks (σ : Option (I × I)) (color : I → Bool) (h k : I)
    (p : I → ℤ) (α : ℤ) (B : Matrix I I F) (c : I → F) (t : ℕ)
    (u : Moment F) : Prop
  | white (x : whiteGuard σ color k = true) (y : u.2.1 = true)
      (z : u.1 ≤ t) (a : credit u t = α+p k) (b : current u t = c k)
  | usual (x : whiteGuard σ color k = false) (y : u.2.1 = false)
      (z : u.1 ≤ t) (a : credit u t = p k-p h) (b : current u t = factor σ B c h k)

theorem check_now : Checks σ color h k p α B c t₀ (watch σ color h k p α B c t₀) := by
  rw [watch]
  split
  next y =>
    refine .white y rfl le_rfl ?_ ?_
    · simp [credit]
    simp [current,used]
  next y =>
    refine .usual (Bool.eq_false_iff.mpr y) rfl le_rfl ?_ ?_
    · simp [credit]
    simp [current,used,contactTime]

theorem Checks.earlier (w : Checks σ color h k p α B c t₀ u) : u.1 ≤ t₀ := by
  cases w <;> assumption

theorem Checks.genuine (w : Checks σ color h k p α K c t₀ u) (r : Panel R K B)
    (q : Handle R color h σ) (e : InCore R h k) :
    Checks σ color h k p α B c t₀ u := by
  cases w with
  | white x y z a b => exact .white x y z a b
  | usual x y z a b => exact .usual x y z a (b.trans (q.force r e).symm)

theorem white_zero (d : Graded B color Bool.not) (x : color i = false) (y : color j = false) :
    B i j = 0 := by
  by_contra z
  have a := d _ _ z
  rw [x,y] at a
  contradiction

theorem Handle.zero (q : Handle R color h σ) (g₀ : Graded B color Bool.not)
    (e : whiteGuard σ color k = true) : factor σ B c h k = 0 := by
  cases q with
  | direct => contradiction
  | through i j t _ _ _ =>
    have z : color k = false := by simpa [whiteGuard] using e
    simp [factor,measure,slope,white_zero g₀ z t.fst,white_zero g₀ z t.snd]

theorem Handle.black (q : Handle R color h σ) (e : whiteGuard σ color k = false)
    (y : σ ≠ none) (s : Scene R B c p α) (m : ∃ d, MonoRow color d c) :
    c k = 0 := by
  cases q with
  | direct => contradiction
  | through i j t _ _ z =>
    obtain ⟨d,q⟩ := m
    have b (k) (u : D.c k ≠ 0) : color k = d := by
      apply q
      rw [s.source] at u
      split at u
      · exact u
      exact (u rfl).elim
    have w : d = false := (Handle.lit z).elim
      (fun y => (b i y).symm.trans t.fst) (fun y => (b j y).symm.trans t.snd)
    have l : color k = true := by simpa [whiteGuard] using e
    by_contra u
    exact (by decide : true ≠ false) (l.symm.trans ((q k u).trans w))

end NR15.Petal
