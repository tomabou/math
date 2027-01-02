import NR15.Tier.TgMove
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


theorem Status.charged (v : Status R x color h K σ k b t z)
    (a : enters z t) : Arm R x color h K σ k t (tag z) := by
  cases v with
  | absent _ _ e | chief _ e => rw [e] at a;exact (by exact Bool.noConfusion a.1)
  | member u => exact u
  | pair v => exact v.charged a

theorem Status.attached (v : Status R x color h K σ k b t z) :
    Chamber.attached z t ↔ InCore R h k ∧ k ≠ h := by
  cases v with
  | absent r _ e => exact iff_of_false (by rw [e];simp [Chamber.attached,tracked,vacant]) (fun y => r y.1)
  | chief c e => simp [c,e,Chamber.attached,tracked,vacant]
  | member u f a => exact iff_of_true a ⟨f,u.diff⟩
  | pair v => exact iff_of_false v.notYet (fun y => v.far y.1)

theorem Status.enters (v : Status R x color h K σ k b t z) (u : Fire w color h) :
    Chamber.enters z t ↔ w.guide.point k = h ∧ k ≠ h := by
  cases v with
  | absent r l e =>
    exact iff_of_false (by rw [e];simp [Chamber.enters,tracked,vacant])
      (fun y => cold_far u (cold u r l) y.1)
  | chief c e => simp [c,e,Chamber.enters,tracked,vacant]
  | member a l e => exact iff_of_true ⟨e.1,a.first.earlier⟩ ⟨u.leader l,a.diff⟩
  | pair v => rw [v.point u,and_iff_left v.ne]

theorem jam_at (a : jam z t) : enters z t := ⟨a.1,Petal.begin a.2.2⟩
theorem mark_at (a : mark z t) : enters z t :=
  ⟨a.1,a.2.elim (fun q => q.2.le) Petal.begin⟩

theorem Status.unblocked (v : Status R x color h K σ k b t z) (u : Fire w color h) :
    ¬jam z t := by
  intro a
  have y := jam_at a
  exact (v.charged y).safe u ((v.enters u).mp y).1 a.2

theorem Status.marked (v : Status R x color h K σ k b t z) (u : Fire w color h) :
    mark z t ↔ w.guide.point k = h ∧ (¬InCore R h k ∨ w.guide.coeff k ≠ 0) := by
  by_cases a : Chamber.enters z t
  · have r := (v.enters u).mp a
    have y : (¬InCore R h k) ↔ (localPair z = true ∧ (tag z).1 = t) := by
      have q : Chamber.attached z t ↔ InCore R h k := v.attached.trans (and_iff_left r.2)
      rw [← q,Chamber.attached,and_iff_right a.1]
      have := a.2
      cases b : localPair z <;> simp <;> omega
    rw [mark,and_iff_right a.1,and_iff_right r.1,y,(v.charged a).signal u r.1]
  refine iff_of_false (mt mark_at a) (fun y => a ((v.enters u).mpr ⟨y.1,?_⟩))
  intro m
  subst k
  have b := y.2.resolve_left (not_not.mpr (show InCore R h h from rfl))
  exact b (by rw [Guide.coeff,ite_eq_right (fun r => r.2 u.pin.symm)])

end NR15.Chamber
