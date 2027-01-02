import NR15.Tier.TgStatus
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

variable {hand : Bool} {o : State F} {b : ℕ} {a : Arc F}
  {α β : ℤ} {γ : F} {y : Forecast F}

variable {z : Agenda F} {e : ℕ}
local notation "z₀" => report σ hand A o b a β γ


theorem cold (v : Fire w color h) (r : ¬ InCore R h k) (l : ¬White R color k) :
    w.res.dark (R.ofAxis k) := by
  by_contra e
  apply l
  intro j y
  apply Bool.eq_false_iff.mpr
  intro p
  have a : ¬w.res.dark (R.ofAxis j) := by rw [y];exact e
  exact r (y.symm.trans (v.core.black _ p a))

theorem cold_far (v : Fire w color h) (u : w.res.dark (R.ofAxis k)) :
    w.guide.point k ≠ h := fun t => w.res.inactive u ((w.guide.hot _).mp (v.hot t).1)

theorem cold_stable (u : w.res.dark (R.ofAxis k)) :
    w.peel.pin k = Wedge.home R k ∧ piles n (hopBack x) k = piles n x k ∧
    py k = px k ∧ M k = Skew.axis F k := by
  have l := (w.guide.cold k).mpr u
  have e : ¬w.opening (w.parts.ofAxis k) := by rw [StepView.marked,Recording.dueNow,l];simp
  have p : w.guide.stage.pin k = Wedge.home R k := ite_eq_right (w.res.inactive u)
  refine ⟨(intact e).1.trans p,?_,?_,(steady e).trans (w.guide.trivial_vec (w.res.inactive u))⟩
  · have r : ¬Save.Fused w.guide (w.guide.toHead k) := fun q =>
      (by decide : (0:ℕ) ≠ 2) (l.symm.trans ((w.guide.stage.common k).symm.trans q.1))
    rw [(intact e).2.2,Look.stored,Save.record,ite_eq_right r,Save.update,l]
    simp
  rw [peel_price w,Look.price,Guide.advance,(w.guide.waits _).mpr u]
  simp

theorem cold_next (v : Fire w color h) (r : ¬ InCore R h k) (l : ¬White R color k) :
    ¬ InCore ry h k ∧ ¬White ry color k := by
  have u := cold v r l
  refine ⟨mt v.joined.mp (cold_far v u),fun z => l (fun j y => z j (Subtype.ext ?_))⟩
  exact (cold_stable (w:=w) (k:=j) (by rw [y];exact u)).1.trans
    ((congrArg R.hub y).trans (cold_stable (w:=w) u).1.symm)

end NR15.Chamber
