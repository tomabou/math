import NR15.Tier.SxChoice
import NR53.Interval
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}

def measure (σ : Option (I × I)) (B : Matrix I I F) (c : I → F) (k : I) :=
  match σ with
  | none => c k
  | some (i,j) => slope c (B k) i j

def excess (σ : Option (I × I)) (p : I → ℤ) (α : ℤ) :=
  match σ with
  | none => α
  | some (i,j) => α+p i+p j

def factor (σ : Option (I × I)) (B : Matrix I I F) (c : I → F) (h k : I) :=
  if k = h then 0 else measure σ B c k / measure σ B c h

def flash (σ : Option (I × I)) (B : Matrix I I F) (c : I → F)
    (p : I → ℤ) (h k : I) :=
  if p h = p k then factor σ B c h k else 0

theorem two_light (s : Scene R B c p α) :
    D.B k i * D.c j =
      if p k + (α+p i+p j) = 0 then B k i * c j else 0 := by
  rw [s.edge,s.source]
  by_cases m : B k i = 0
  · simp [m]
  by_cases n : c j = 0
  · simp [n]
  have a := s.pair _ _ m
  have b := s.single _ n
  split_ifs <;> first | omega | simp

theorem ray (s : Scene R B c p α) :
    measure σ D.B D.c k =
      if p k + excess σ p α = 0 then measure σ B c k else 0 := by
  cases σ with
  | none => exact (s.source _).trans (by rw [add_comm];rfl)
  | some z =>
    obtain ⟨i,j⟩ := z
    rw [measure,measure,slope,slope,two_light s,two_light s,excess,
      show α+p j+p i = α+p i+p j by ring]
    split <;> simp

theorem slope_slack (s : Scene R B c p α) (a : measure σ B c k ≠ 0) :
    0 ≤ p k + excess σ p α := by
  cases σ with
  | none => rw [add_comm];exact s.single _ a
  | some z =>
    obtain ⟨i,j⟩ := z
    rw [measure,slope] at a
    rw [excess]
    by_contra d
    have y : B k i*c j = 0 := by
      by_contra b
      obtain ⟨u,v⟩ := mul_ne_zero_iff.mp b
      have := s.pair _ _ u;have := s.single _ v;omega
    have w : B k j*c i = 0 := by
      by_contra b
      obtain ⟨u,v⟩ := mul_ne_zero_iff.mp b
      have := s.pair _ _ u;have := s.single _ v;omega
    exact a (by rw [y,w,sub_zero])

theorem lift_measure (s : Scene R B c p α) (a : measure σ D.B D.c h ≠ 0) :
    p h + excess σ p α = 0 ∧
    measure σ D.B D.c h = measure σ B c h ∧ measure σ B c h ≠ 0 := by
  by_cases e : p h + excess σ p α = 0
  · have z := (ray (σ:=σ) (k:=h) s).trans (ite_eq_left e)
    exact ⟨e,z,fun x => a (z.trans x)⟩
  rw [ray s,ite_eq_right e] at a
  exact (a rfl).elim

theorem lift_factor (s : Scene R B c p α) (a : measure σ D.B D.c h ≠ 0) :
    factor σ D.B D.c h = flash σ B c p h := by
  obtain ⟨e,z,_⟩ := lift_measure s a
  funext k
  rw [flash,factor,factor,z,ray s]
  split_ifs <;> first | omega | simp

end NR15.Petal
