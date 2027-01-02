import NR15.Tier.TeSide
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Chamber
open NR53 Finset Matrix Module Skew Skew.Hubs Front Wedge Classical Phys Phys.Bands
open NR15.Petal NR15.TwinTree NR15.Solo
variable {F : Type} [Field F] {n : ℕ}
  {p q r : Fin n → ℤ} {h : Fin n} {i j k : Fin n} {S L : Set (Fin n)}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {E : R.Resolution} {g : Guide E} {o : H → Prop}
  {m : Mode F} {color : Fin n → Bool} {s : State F} {x : Cabinet F} [DecidableEq F]
  {w : Look R x P}
open NR53.Repair
variable {K : Matrix (Fin n) (Fin n) F} {σ : Option (Fin n × Fin n)}
  {f : Fin n → F}
local notation "px" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst x))))
local notation "py" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst (hopBack x)))))
local notation "rx" => startHubs R (Prod.fst (Prod.fst x))
local notation "ry" => w.peel.hubs
local notation "M" => TickMatrix w
local notation "d" => elapsed x

local notation "sy" => startHubs ry (Prod.fst (Prod.fst (hopBack x)))
local notation "az" => Prod.fst (Prod.snd (Prod.fst (Prod.fst x)))

variable {t l : ℕ} {u : Moment F} {A : ArrayIn F}

variable {k' : Fin n} {target : Prop}


def White (R : Hubs D H) (color : Fin n → Bool) (k : Fin n) :=
  ∀ j, R.ofAxis j = R.ofAxis k → color j = false

def OnHead (w : Look R x P) (k : Fin n) :=
  D.c ⬝ᵥ w.guide.vec k ≠ 0 ∧ -1 + w.guide.velocity k < 0 ∧
    x.1.1.2.1 + evalAt n x.1.1.1.2 k + (elapsed x:ℤ)*(-1+w.guide.velocity k) = 0

def OnEdge (w : Look R x P) (k j : Fin n) :=
  w.guide.point k ≠ w.guide.point j ∧ w.guide.vec k ⬝ᵥ D.B *ᵥ w.guide.vec j ≠ 0 ∧
  w.guide.velocity k + w.guide.velocity j < 0 ∧
    evalAt n x.1.1.1.2 k + evalAt n x.1.1.1.2 j +
      (elapsed x:ℤ)*(w.guide.velocity k + w.guide.velocity j) = 0

structure Clear (w : Look R x P) (color : Fin n → Bool) (h : Fin n) : Prop where
  deplete : ∀ k, w.opening (w.parts.ofAxis k) → w.guide.point k ≠ h → White R color k
  head : ∀ k, OnHead w k → w.guide.point k ≠ h → White R color k
  cross : ∀ k j, OnEdge w k j → w.guide.point k ≠ h → White R color k

theorem OnEdge.flip (e : OnEdge w k j) : OnEdge w j k := by
  obtain ⟨a,b,u,v⟩ := e
  rw [OnEdge,D.form.skew,add_comm (w.guide.velocity j),add_comm (evalAt _ _ j)]
  exact ⟨a.symm,neg_ne_zero.mpr b,u,v⟩

theorem OnEdge.speed (e : OnEdge w k j) : w.guide.velocity k ≤ 0 := by
  have := w.guide.possible j
  have := e.2.2.1
  omega

theorem OnEdge.ne (e : OnEdge w k j) (v : Fire w color h) (b : Graded D.B color Bool.not) :
    color k ≠ color j := by
  intro y
  apply e.2.1
  apply sum_eq_zero
  intro i _
  by_cases a : w.guide.vec k i = 0
  · exact mul_eq_zero_of_left a _
  apply mul_eq_zero_of_right
  change D.B i ⬝ᵥ w.guide.vec j = 0
  apply sum_eq_zero
  intro l _
  by_cases z : w.guide.vec j l = 0
  · exact mul_eq_zero_of_right _ z
  apply mul_eq_zero_of_left
  by_contra u
  have r := b _ _ u
  have e := v.core.parallel _ _ a
  have m := v.core.parallel _ _ z
  cases q : color k <;> simp [q] at y e <;> grind

theorem Fire.speed (v : Fire w color h) (a : w.guide.point k = h)
    (b : w.guide.velocity k ≤ 0) :
    k ≠ h ∧ w.guide.velocity k = -1 ∧ w.guide.active k := by
  have r := w.guide.speed k
  rw [(v.hot a).1,(v.hot a).2] at r
  simp only [OfNat.ofNat_ne_zero,↓reduceIte] at r
  split at r
  · omega
  next e => exact ⟨Ne.symm e,r,(w.guide.falls _).mp r⟩

end NR15.Chamber
