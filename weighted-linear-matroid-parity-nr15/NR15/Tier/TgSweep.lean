import NR15.Tier.TgSignal
import NR15.Tier.TgThrough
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


def Alert (cards : Fin n → Agenda F) (t : ℕ) := ∃ k, ring (cards k) t
def Refusal (cards : Fin n → Agenda F) (t : ℕ) := ∃ k, jam (cards k) t
def Stamp (cards : Fin n → Agenda F) (t : ℕ) := ∃ k, mark (cards k) t

structure Sweep (R : Hubs D H) (x : Cabinet F) (color : Fin n → Bool) (h : Fin n)
    (K : Matrix (Fin n) (Fin n) F) (σ : Option (Fin n × Fin n))
    (b t : ℕ) (cards : Fin n → Agenda F) : Prop where
  ground : Ground R x color h K σ
  all : ∀ k, Status R x color h K σ k b t (cards k)

theorem Sweep.next (v : Sweep R x color h K σ b t cards)
    (u : Fire w color h) (g : Ground ry (hopBack x) color h (twist M K) σ)
    (y : t+d < b) : Sweep ry (hopBack x) color h (twist M K) σ b (t+d) cards :=
  ⟨g,fun k => (v.all k).next u g y⟩

theorem Sweep.echo (v : Sweep R x color h K σ b t cards)
    (u : Fire w color h) (y : t+d < b) :
    Echo w color h K σ (Alert cards (t+d)) := by
  refine ⟨u,v.ground,?_,?_⟩
  · intro k p r
    obtain ⟨a,e⟩ := (v.all k).arm u p r
    exact ⟨_,_,a,fun m => ⟨_,e m⟩⟩
  intro k p r
  obtain ⟨i,j,A,s,c,a,e⟩ := (v.all k).side u y p r
  exact ⟨_,_,_,_,c,a,fun m => ⟨_,e m⟩⟩

theorem Sweep.predict (v : Sweep R x color h K σ b t cards)
    (u : Fire w color h) (y : t+d < b) (p : t < l) (r : l ≤ t+d)
    (a : Alert cards l) : l = t+d ∧ alarm w := by
  obtain ⟨k,m⟩ := a
  exact (v.all k).signal u y p r m

theorem Sweep.allow (v : Sweep R x color h K σ b t cards)
    (u : Ready w color h) : w.guide.point h = h ↔ ¬Refusal cards t := by
  refine ⟨fun p ⟨k,y⟩ => (v.all k).unblocked ⟨u.core,p⟩ y,?_⟩
  intro a
  have q := v.ground.handle
  rw [q.access u.core u.zone w.state.root.scene u.switch]
  by_cases m : σ = none
  · exact .inl m
  have safe (k) (v₀ : enters (cards k) t) (r : eqRow D x.1.1 k ≠ 0) : False :=
    a ⟨k,((v.all k).blocked u v₀).mpr ⟨m,r⟩⟩
  refine .inr ⟨?_,?_⟩
  · rintro ⟨k,y,e⟩
    by_cases d₁ : k = h
    · subst k
      cases q with
      | direct => contradiction
      | through _ _ _ _ l => exact e l
    exact safe _ ((v.all k).current y d₁) e
  intro i j y r
  by_contra z
  rcases y.lit r with e|e
  · exact safe _ (((v.all i).through w.state y (.inl rfl)).mpr z) e
  exact safe _ (((v.all j).through w.state y (.inr rfl)).mpr z) e

end NR15.Chamber
