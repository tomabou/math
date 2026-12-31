import Rank2.Forest.PrimalContract

/-!
# Output relations stable under extension of scalars

The simulated worker can append a further computation before leaving
its working field. Its integer and Boolean results must descend to the
ground field. Its scalar output must remain valid over an extension.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Primal
open Pencil Polynomial

variable {n p m k : ℕ} {K : Type} [Field K]

abbrev Tuple (n p m : ℕ) := Both (Record n p m) (Point m)
abbrev Post (n p m : ℕ) := Code (Both (Data n p m) (Tuple n p m)) (Tuple n p m)

def emptyReport (n p m : ℕ) : Report n p m :=
  (0,fun _ => false,fun _ => false,fun _ => false)

structure ResultLaw where
  recorded : ∀ {n p m : ℕ} {K : Type} [Field K], Data n p m K → Report n p m → Prop
  realizes : ∀ {n p m : ℕ} {K : Type} [Field K], Data n p m K → Report n p m → (Fin m → K) → Prop
  record : ∀ {n p m : ℕ} {K : Type} [Field K] {a : Data n p m K} {y : Report n p m}
    {x : Fin m → K}, realizes a y x → recorded a y
  descend : ∀ {n p m : ℕ} {K L : Type} [Field K] [Field L] {a : Data n p m K}
    {y : Report n p m} {f : K →+* L}, recorded (extend f a) y → recorded a y
  ascend : ∀ {n p m : ℕ} {K L : Type} [Field K] [Field L] {a : Data n p m K}
    {y : Report n p m} {x : Fin m → K}, realizes a y x →
      ∀ (f : K →+* L), realizes (extend f a) y (f ∘ x)

namespace ResultLaw

def Valid (R : ResultLaw) (a : Data n p m K) (y : Solution n p m k K) : Prop :=
  R.recorded a y.1 ∧
  (∀ (L : Type) [Field L] [IsAlgClosed L] (f : K →+* L),
      (∃ x, Decodes f y.2 x) ∧ ∀ x, Decodes f y.2 x → R.realizes (extend f a) y.1 x) ∧
  (∀ (_ : CharZero K) (j : Fin k), R.realizes a y.1 (fun i => y.2.2 i j j))

def Works (R : ResultLaw) (q : Proc n p m k) (w : ℕ) (P : ℕ[X]) : Prop :=
  (∀ (K : Type) [Field K] [DecidableEq K] (a : Data n p m K),
    let h := q.run (fun _ => 0) a
    R.Valid a h.val ∧ h.work ≤ w) ∧
  (∀ a : Data n p m ℚ, let h := q.run bits a
    R.Valid a h.val ∧ h.work ≤ w ∧ h.peak ≤ P.eval (inputLength a))

def Speed (R : ResultLaw) (β ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ),
    ∃ (k : ℕ) (_ : 0 < k) (q : Proc n p m k) (w : ℕ),
      R.Works q w P ∧ (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(β+ε))

def Empty (R : ResultLaw) : Prop :=
  ∀ {n p m : ℕ} {K : Type} [Field K], n = 0 ∨ p = 0 →
    ∀ (a : Data n p m K), R.realizes a (emptyReport n p m) 0

end ResultLaw

def Kept (full : Bool) (a : Data n p m K) (s : Support m) :=
  if full then Optimal a s else Pencil.rank a s = Pencil.rank a (Support.all m)

def Indices (full : Bool) (a : Data n p m K) (y : Report n p m) : Prop :=
  y.1 = Pencil.rank a (Support.all m) ∧ Kept full a y.2.1 ∧
  ∃ (I : Fin y.1 ↪ Fin n) (J : Fin y.1 ↪ Fin p),
    Names y.2.2.1 I ∧ Names y.2.2.2 J ∧ minor a y.2.1 I J ≠ 0

def Realization (full : Bool) (a : Data n p m K) (y : Report n p m)
    (x : Fin m → K) : Prop :=
  Indices full a y ∧ numeric a (Support.all m) x = y.1 ∧
  (∀ i, x i ≠ 0 ↔ y.2.1 i = true) ∧
  ∃ (I : Fin y.1 ↪ Fin n) (J : Fin y.1 ↪ Fin p),
    Names y.2.2.1 I ∧ Names y.2.2.2 J ∧
    ((atPoint a (Support.all m) x).submatrix I J).det ≠ 0

namespace Quick

abbrev recorded (a : Data n p m K) (y : Report n p m) := Indices false a y
abbrev realizes (a : Data n p m K) (y : Report n p m) (x : Fin m → K) :=
  Realization false a y x

def Appends (R : ResultLaw) (q : Post n p m) (w : ℕ) (P : ℕ[X]) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ)
    (a : Data n p m K) (y : Report n p m) (x : Fin m → K),
    InputBound g b a → Stage.Bounded g b x → realizes a y x →
    ∃ z t, Run.Meets (q.run (height g) (a,y,x)) (z,t) w (P.eval (n+p+m+b)) ∧
      R.realizes a z t

def PostSpeed (R : ResultLaw) (ε : ℝ) : Prop :=
  ∃ (D : ℝ) (P : ℕ[X]), 0 < D ∧ ∀ (n p m : ℕ), 0 < n → 0 < p →
    ∃ (q : Post n p m) (w : ℕ), Appends R q w P ∧
      (w:ℝ) ≤ D*((extent n p m:ℝ)^(9/4+ε) + (width m:ℝ)^(599/200+ε))

end Quick
end Rank2.Primal

