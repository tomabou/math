import NR15.Tier.TgEntry
import NR15.Tier.TgIdle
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


theorem Pairing.next (v : Pairing R x color h K σ k b t z i j A s)
    (u : Fire w color h) (q : w.guide.point k ≠ h)
    (g : Ground ry (hopBack x) color h (twist M K) σ) (y : t+d < b) :
    Pairing ry (hopBack x) color h (twist M K) σ k b (t+d) z i j A
      (step s (mode A s) d) := by
  rw [v.data.point w v.either] at q
  have e := (v.data.legal u q).1
  have l := v.data.next u q g
  have j₀ := twice ((v.data.predict u).2 q)
  have r := j₀.link v.data.ready.tight v.data.coil
  refine ⟨l,by rw [step_time,v.time_eq],?_⟩
  obtain ⟨hand,a,o,c,p,a₀,rfl⟩ := v.seen
  rw [← v.time_eq] at y
  refine ⟨hand,a,o,c,p.next (NR15.Solo.choose _ _) e y (l.solid w.next),?_,?_⟩
  · rw [source_next w]
    exact a₀.step r
  rw [source_next w,move_axis u.boss,u.wage]
  rw [show px h + (d:ℤ) - ↑(t+d) = px h - t by omega]

theorem Arm.status (v : Arm R x color h K σ k t (tag z))
    (u : Fire w color h) (q : w.guide.point k = h)
    (g : Ground ry (hopBack x) color h (twist M K) σ)
    (m : tracked z = true) (s₀ : Lasted z) :
    Status ry (hopBack x) color h (twist M K) σ k b (t+d) z := by
  have a := u.joined.mpr q
  exact .member (g.arm a v.diff (v.tick u q)) a
    ⟨m,.inr (v.first.earlier.trans_lt (Nat.lt_add_of_pos_right w.pos))⟩ s₀

theorem Pairing.point (v : Pairing R x color h K σ k b t z i j A s) (u : Fire w color h) :
    w.guide.point k = h ↔ enters z t := by
  rw [v.data.point w v.either,v.join,(v.data.predict u).1]

theorem Status.next (v : Status R x color h K σ k b t z)
    (u : Fire w color h) (g : Ground ry (hopBack x) color h (twist M K) σ) (y : t+d < b) :
    Status ry (hopBack x) color h (twist M K) σ k b (t+d) z := by
  cases v with
  | absent r l q =>
    obtain ⟨r',l'⟩ := cold_next u r l
    exact .absent r' l' q
  | chief c e => exact .chief c e
  | member a l q g₀ => exact a.status u (u.leader l) g q.1 g₀
  | pair v =>
    by_cases e : w.guide.point k = h
    · have r := (v.point u).mp e
      exact (v.charged r).status u e g r.1 v.history.2
    exact .pair (v.next u e g y)

end NR15.Chamber
