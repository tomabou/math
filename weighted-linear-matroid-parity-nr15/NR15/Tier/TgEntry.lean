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


theorem Pairing.join (v : Pairing R x color h K σ k b t z i j A s) :
    enters z t ↔ (mode A s).1 = 3 := by
  obtain ⟨hand,a,o,_,p,_,rfl⟩ := v.seen
  rw [← v.time_eq]
  exact arrive p

theorem Pairing.notYet (v : Pairing R x color h K σ k b t z i j A s) :
    ¬attached z t := by
  obtain ⟨_,_,_,_,p,_,rfl⟩ := v.seen
  rw [← v.time_eq]
  exact unstarted p

theorem Pairing.history (v : Pairing R x color h K σ k b t z i j A s) :
    localPair z = true ∧ Lasted z := by
  obtain ⟨_,_,_,_,_,_,rfl⟩ := v.seen
  exact ⟨rfl,fun _ => latest⟩

theorem Pairing.entry (v : Pairing R x color h K σ k b t z i j A s)
    (u : enters z t) : (tag z).1 = t := by
  have g := v.join.mp u
  obtain ⟨_,_,_,_,p,_,rfl⟩ := v.seen
  rw [acting p g,wish_time,v.time_eq]

theorem Pairing.charges (v : Pairing R x color h K σ k b t z i j A s)
    (u : enters z t) (L : Matrix (Fin n) (Fin n) F) :
    Checks σ color h k px az L D.c t (tag z) := by
  have g := v.join.mp u
  obtain ⟨hand,a,o,r,p,y,rfl⟩ := v.seen
  rw [acting p g,← v.time_eq]
  apply wish_ok v.white v.ne y.1
  · rw [r]
    cases hand
    · exact v.data.join.two
    exact v.data.join.one
  rw [r]
  cases hand
  · exact y.2.2
  exact y.2.1

theorem Pairing.charged (v : Pairing R x color h K σ k b t z i j A s)
    (u : enters z t) : Arm R x color h K σ k t (tag z) :=
  ⟨v.data.ready,v.ne,v.charges u _,v.charges u _⟩

theorem Pairing.ring (v : Pairing R x color h K σ k b t z i j A s)
    (u : Fire w color h) (q : w.guide.point k ≠ h)
    (y : t+d < b) (p : t < l) (r : l ≤ t+d) :
    Chamber.ring z l ↔ l = t+d ∧ NR15.Solo.Event A s (mode A s) d := by
  rw [v.data.point w v.either] at q
  have e := (v.data.legal u q).1
  obtain ⟨_,_,_,_,m₀,_,rfl⟩ := v.seen
  rw [← v.time_eq] at y p r ⊢
  exact report_ring m₀ e y p r

end NR15.Chamber
