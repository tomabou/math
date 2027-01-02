import NR15.Tier.TgView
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


theorem of_part (u : Outer rx color h i j) (r : k = i ∨ k = j) :
    R.ofAxis k = R.ofAxis i ∧ ¬InCore R h k ∧ White R color k := by
  have e : R.ofAxis k = R.ofAxis i := by
    rcases r with rfl|rfl
    · rfl
    exact u.right
  refine ⟨e,fun y => u.other (e.symm.trans y),?_⟩
  intro l t
  rcases u.only l (t.trans e) with rfl|rfl
  · exact u.fst
  exact u.snd

theorem Pairing.unique (v : Pairing R x color h K σ k b t z i j A s)
    {p l : Fin n} (u : Outer rx color h p l) (r : k = p ∨ k = l) : i = p ∧ j = l := by
  have a := v.data.part
  have e := ((of_part a v.either).1.symm).trans (of_part u r).1
  have q : i = p := a.left.symm.trans ((congrArg R.hub e).trans u.left)
  exact ⟨q,(u.only _ (Eq.trans a.right e)).resolve_left (fun y => a.diff (q.trans y.symm))⟩

theorem Status.through (v : Status R x color h K σ k b t z) (w : Stacked R x P)
    (u : Outer rx color h i j) (r : k = i ∨ k = j) :
    Chamber.enters z t ↔ ¬Free rx color h (flash σ D.B D.c px h) i j := by
  obtain ⟨_,y,m⟩ := of_part u r
  cases v with
  | absent _ l => exact (l m).elim
  | chief e => exact (y (congrArg R.ofAxis e)).elim
  | member _ l => exact (y l).elim
  | pair p =>
    obtain ⟨rfl,rfl⟩ := p.unique u r
    exact p.join.trans (p.data.free w)

theorem Status.current (v : Status R x color h K σ k b t z)
    (e : InCore R h k) (q : k ≠ h) : Chamber.enters z t := by
  cases v with
  | absent r => exact (r e).elim
  | chief r => contradiction
  | member a _ m => exact ⟨m.1,a.first.earlier⟩
  | pair p => exact (p.far e).elim

theorem Status.blocked (v : Status R x color h K σ k b t z)
    (r : Ready w color h) (e : Chamber.enters z t) :
    jam z t ↔ σ ≠ none ∧ eqRow D x.1.1 k ≠ 0 := by
  rw [jam,and_iff_right e.1]
  have a := v.charged e
  exact a.actual.blocked a.ready.handle w.state.root.scene r.core

end NR15.Chamber
