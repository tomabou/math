import NR15.Tier.TeGround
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


structure Arm (R : Hubs D H) (x : Cabinet F) (color : Fin n → Bool) (h : Fin n)
    (K : Matrix (Fin n) (Fin n) F) (σ : Option (Fin n × Fin n)) (k : Fin n)
    (t : ℕ) (u : Moment F) : Prop where
  ready : Ground R x color h K σ
  diff : k ≠ h
  first : Checks σ color h k (evalAt n x.1.1.1.2) x.1.1.2.1 K D.c t u
  actual : Checks σ color h k (evalAt n x.1.1.1.2) x.1.1.2.1 D.B D.c t u

theorem Ground.arm (v : Ground R x color h K σ) (a : InCore R h k) (b : k ≠ h)
    (e : Checks σ color h k px az K D.c t u) :
    Arm R x color h K σ k t u :=
  ⟨v,b,e,e.genuine v.panel v.handle a⟩

variable {r : Arm R x color h K σ k t u}

theorem Arm.signal (r : Arm R x color h K σ k t u)
    (v : Fire w color h) (e : w.guide.point k = h) :
    Petal.signal u t ↔ w.guide.coeff k ≠ 0 :=
  r.actual.early r.ready.handle r.ready.graded w.state.root.scene v.core v.pin e

theorem Arm.paid (r : Arm R x color h K σ k t u)
    (v : Fire w color h) (e : w.guide.point k = h) :
    w.guide.coeff k = payment u t :=
  r.actual.now r.ready.handle r.ready.graded w.state.root.scene v.core v.pin e

theorem Arm.delay (r : Arm R x color h K σ k t u)
    (v : Fire w color h) (e : w.guide.point k = h) :
    Petal.Timed u t d (alarm w) := by
  apply r.actual.continues r.ready.handle w.state.root.scene v.core v.pin e
    r.ready.graded _ (shield w) w.pos
  rw [Guide.active,ite_eq_left ((w.guide.hot _).mp (v.hot e).1),e]
  exact r.diff

theorem Arm.safe (r : Arm R x color h K σ k t u)
    (v : Fire w color h) (e : w.guide.point k = h) :
    ¬blocked u t :=
  r.actual.armed r.ready.handle w.state.root.scene v.core v.pin e

theorem Arm.tick (r : Arm R x color h K σ k t u)
    (v : Fire w color h) (e : w.guide.point k = h) :
    Checks σ color h k py (hopBack x).1.1.2.1 (twist M K) w.peel.family.c (t+d) u := by
  rw [source_next w]
  have b := r.ready
  exact r.first.advance (r.delay v e) (v.lower e r.diff) v.wage (b.zero w.state)
    r.diff (v.handle b.handle b.tight).1 v.boss (by rw [v.axis e,r.paid v e])

end NR15.Chamber
