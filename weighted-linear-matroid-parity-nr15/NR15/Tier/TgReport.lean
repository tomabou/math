import NR15.Tier.TgAgenda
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


theorem tracked_report : tracked z₀ = true ↔ joins (route A o b) := by
  simp only [tracked,report,sheet,decide_eq_true_eq,filed (show 5 < 6 by decide),NR15.Solo.joins]

theorem time_report : (tag z₀).1 = noon (route A o b) := by
  change (wish _ _ ((file (route A o b) 6) 5).1 _ _ _).1 = _
  rw [wish_time,filed (show 5 < 6 by decide)]
  rfl

theorem stamp (u : localPair z = true) {l : ℕ} (e : Message (diary z) l) :
    ring z l := .inl ⟨u,e⟩

theorem latest : ∀ t, Message (diary z₀) t → t ≤ (tag z₀).1 := by
  intro t w
  change Message (file (route A o b) 6) t at w
  obtain ⟨i,h,r⟩ := list_message.mp w
  rw [time_report,← r]
  exact stamps A o b h

theorem tempo : Message (diary z₀) (tag z₀).1 := by
  rw [time_report]
  exact list_message.mpr ⟨5,le_rfl,rfl⟩

theorem arrive (q : Visit A o b s) :
    enters z₀ (time s) ↔ (mode A s).1 = 3 := by
  rw [enters,tracked_report,time_report,q.join]

theorem acting (q : Visit A o b s) (m₀ : (mode A s).1 = 3) :
    tag z₀ = wish σ.isSome hand s a β γ := by
  change wish _ _ ((file (route A o b) 6) 5).1 _ _ _ = _
  rw [filed (show 5 < 6 by decide),q.joined m₀]

theorem unstarted (q : Visit A o b s) : ¬attached z₀ (time s) := by
  rintro ⟨r,v⟩
  have w := v.resolve_left (by exact (by decide : true ≠ false))
  have n := (arrive q).mp ⟨r,w.le⟩
  rw [acting q n,wish_time] at w
  exact (lt_irrefl _ w)

theorem report_ring (q : Visit A o b s)
    (v : Legal A s (mode A s) e)
    (y : time s + e < b) (p : time s < t) (r : t ≤ time s + e) :
    ring z₀ t ↔ t = time s + e ∧ NR15.Solo.Event A s (mode A s) e := by
  have a : ∀ i, time s < i → i ≤ time s+e →
      (Message (diary z₀) i ↔ i = time s+e ∧ NR15.Solo.Event A s (mode A s) e) :=
    fun _ n m => list_message.trans (q.signal (NR15.Solo.choose _ _) v y n m)
  refine ⟨?_,fun x => .inl ⟨rfl,(a t p r).mpr x⟩⟩
  rintro (⟨_,h⟩|⟨g,h⟩)
  · exact (a _ p r).mp h
  have m : time s < (tag z₀).1 := lt_of_not_ge fun z => v.small.ne
    ((arrive q).mp ⟨g,z⟩)
  have l := Petal.begin h
  obtain ⟨x,u⟩ := (a _ m (l.trans r)).mp tempo
  exact ⟨by omega,u⟩

end NR15.Chamber
