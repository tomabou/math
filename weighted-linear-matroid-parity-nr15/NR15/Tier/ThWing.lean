import NR15.Tier.ThProfile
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

variable {cap goal : ℕ}
variable {N : Matrix (Fin n) (Fin n) F} {origin : Cabinet F}
  {pairs : Fin n → Fin n × Fin n}
local notation "pp" => evalAt n (Prod.snd (Prod.fst (Prod.fst (Prod.fst origin))))


inductive Wing (origin : Cabinet F) (R : Hubs D H) (x : Cabinet F)
    (color : Fin n → Bool) (h : Fin n) (K : Matrix (Fin n) (Fin n) F)
    (σ : Option (Fin n × Fin n)) (k : Fin n) (b t : ℕ) (z : Agenda F)
    (i j : Fin n) (N : Matrix (Fin n) (Fin n) F) : Prop
  | absent (far : ¬ InCore R h k) (dark : ¬ White R color k) (eq : z = vacant F)
      (quiet : Sleeping origin x k N)
  | chief (center : k = h) (eq : z = vacant F)
  | member (arm : Arm R x color h K σ k t (tag z)) (here : InCore R h k)
      (on : attached z t) (past : Lasted z) (info : Carried origin x h i j k t z N)
  | pair {A : ArrayIn F} {s : State F}
      (couple : Pairing R x color h K σ k b t z i j A s)
      (row₁ : N i = ray i j (left s).2) (row₂ : N j = ray i j (right s).2)

theorem Wing.status (v : Wing origin R x color h K σ k b t z i j N) :
    Status R x color h K σ k b t z := by
  cases v with
  | absent f l r => exact .absent f l r
  | chief c e => exact .chief c e
  | member a l m p => exact .member a l m p
  | pair v => exact .pair v

theorem Wing.join (v : Carried origin x h i j k t z N)
    (a : Arm R x color h K σ k t (tag z))
    (u : Fire w color h) (q : w.guide.point k = h)
    (g : Ground ry (hopBack x) color h (twist M K) σ)
    (m : tracked z = true) (s₀ : Lasted z) (r : N h = Skew.axis F h) :
    Wing origin ry (hopBack x) color h (twist M K) σ k b (t+d) z i j (M*N) := by
  have z₁ := u.joined.mpr q
  exact .member (g.arm z₁ a.diff (a.tick u q)) z₁
    ⟨m,.inr (a.first.earlier.trans_lt (Nat.lt_add_of_pos_right w.pos))⟩ s₀ (v.next a u q r)

theorem Wing.next (v : Wing origin R x color h K σ k b t z i j N)
    (u : Fire w color h) (g : Ground ry (hopBack x) color h (twist M K) σ)
    (y : t+d < b) (r : N h = Skew.axis F h) :
    Wing origin ry (hopBack x) color h (twist M K) σ k b (t+d) z i j (M*N) := by
  cases v with
  | absent f l q m =>
    obtain ⟨r',l'⟩ := cold_next u f l
    exact .absent r' l' q (m.next (cold u f l))
  | chief c e => exact .chief c e
  | member a l e p v => exact join v a u (u.leader l) g e.1 p r
  | pair v r₁ r₂ =>
    by_cases e : w.guide.point k = h
    · have z₁ := (v.point u).mp e
      exact join (v.carried z₁ r₁ r₂) (v.charged z₁) u e g z₁.1 v.history.2 r
    have j₀ := mt (Eq.trans (v.data.point w v.either)) e
    have y₀ := twice ((v.data.predict u).2 j₀)
    obtain ⟨l,r⟩ := both_rays (y₀.link v.data.ready.tight v.data.coil) r₁ r₂
    exact .pair (v.next u e g y) l r

end NR15.Chamber
