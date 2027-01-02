import NR15.Tier.TgSweep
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

variable {cards : Fin n → Agenda F}


theorem Refusal.alert (v : Refusal cards l) : Alert cards l := by
  obtain ⟨k,a,q,r⟩ := v
  exact ⟨k,.inr ⟨a,r⟩⟩

theorem EntryTime (v : Status R x color h K σ k b 0 z) (u : localPair z = true) :
    Message (diary z) (tag z).1 := by
  cases v with
  | absent _ _ e | chief _ e => rw [e] at u;contradiction
  | member _ _ a =>
    rcases a.2 with e|e
    · exact (by rw [u] at e;contradiction)
    exact (Nat.not_lt_zero _ e).elim
  | pair p =>
    obtain ⟨_,_,_,_,_,_,rfl⟩ := p.seen
    exact tempo

theorem Sweep.stamped (v : Sweep R x color h K σ b 0 cards) (a : Stamp cards l) :
    Alert cards l := by
  obtain ⟨k,t₀,r⟩ := a
  rcases r with ⟨m,y⟩|r
  · exact ⟨_,.inl ⟨m,y ▸ EntryTime (v.all k) m⟩⟩
  exact ⟨_,.inr ⟨t₀,r⟩⟩

theorem Fire.shared (v : Fire w color h) :
    w.guide.toHead k = w.guide.toHead h ↔ w.guide.point k = h := by
  rw [Subtype.ext_iff]
  change w.guide.stage.pin k = w.guide.stage.pin h ↔ _
  rw [w.guide.joined,v.pin]

theorem Sweep.record (v : Sweep R x color h K σ b t cards) (u : Fire w color h) :
    Stamp cards t ↔ ¬Save.Fused w.guide (w.guide.toHead h) := by
  have a (k) : Wedge.home rx k = (w.guide.toHead h).val ↔ InCore R h k := by
    have x₀ : Wedge.home rx h = h := u.core.old
    have y : (w.guide.toHead h).val = h := (u.hot u.pin).2
    rw [show (w.guide.toHead h).val = Wedge.home rx h from y.trans x₀.symm]
    exact home_iff _ _ _
  constructor
  · rintro ⟨k,r⟩ e
    obtain ⟨b,m⟩ := ((v.all _).marked u).mp r
    obtain ⟨g,f⟩ := e.2 k (u.shared.mpr b)
    exact m.elim (fun x => x ((a k).mp g)) (fun x => x f)
  intro e
  by_contra r
  apply e
  refine ⟨(w.guide.stage.common _).trans (u.hot u.pin).1,fun k q => ?_⟩
  have l : ¬(¬InCore R h k ∨ w.guide.coeff k ≠ 0) :=
    fun y => r ⟨k,((v.all _).marked u).mpr ⟨u.shared.mp q,y⟩⟩
  simp only [not_or,not_not,ne_eq] at l
  exact ⟨(a k).mpr l.1,l.2⟩

end NR15.Chamber
