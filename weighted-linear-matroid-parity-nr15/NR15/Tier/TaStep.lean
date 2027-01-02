import NR15.Tier.TaTicket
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
variable {V L : Type} {D' : Family F I V} {R' : Hubs D' L}
  {p' : I → ℤ} {α' : ℤ} {s' : State F}

def axle (s : State F) (m : Mode F) (d : ℕ) :=
  m.2 - if opens s m d then (coil s).2 else 0

def rate (d : ℕ) (v : ℤ) := (d:ℤ)*v

structure Link (i j : I) (M : Matrix I I F)
    (p p' : I → ℤ) (s : State F) (m : Mode F) (d : ℕ) : Prop where
  firstAxis : M i = axis F i
  lastAxis : M j = axis F j - axle s m d • axis F i
  one : p' i = p i + rate d (1-first m)
  two : p' j = p j + rate d (1-last m)

theorem Link.keeps (v : Link i j M p p' s m d₀) : Keeps (some (i,j)) M :=
  keep_step v.firstAxis v.lastAxis

theorem rate_eq (d k : ℕ) : rate d (1-(k:ℤ)) = d - ↑(k*d) := by
  rw [rate,Nat.cast_mul];ring

theorem Link.prices (v : Link i j M p p' s m d₀)
    (a : (left s).1 = p i) (b : (right s).1 = p j) :
    (left (step s m d₀)).1 = p' i ∧ (right (step s m d₀)).1 = p' j := by
  rw [step_left,step_right,total,total,v.one,v.two,rate_eq,rate_eq]
  dsimp only
  rw [back_price,a,b]
  omega

theorem light (a : Arc F) :
    probe a.2 (right (step s m d₀)).2 =
      probe a.2 (right s).2 - axle s m d₀*probe a.2 (left s).2 := by
  change probe _ (rolledBack _ _ _).2 = _
  unfold axle rolledBack
  split <;> simp only [rolled,shear,probe_tweak] <;> ring

theorem Read.step (u : Read s i j r₁ α z) (a : Link i j M p p' s m d₀) :
    Read (step s m d₀) i j r₁ (α-d₀) (M *ᵥ z) := by
  refine ⟨by rw [step_time,u.1];push_cast;ring,?_,?_⟩
  · rw [move_axis a.firstAxis]
    exact u.2.1
  rw [light,move_action a.lastAxis,u.2.1,u.2.2]

end NR15.Petal
