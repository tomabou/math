import NR15.Tier.TlPay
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

variable {count date : ℕ → ℕ} {u₀ v₀ w₀ : Pile F}
  {i₀ j₀ k₀ r₀ : ℕ}
variable {originPin : ℕ}
local notation "id₀" => Prod.fst (pairs k)
local notation "slot₀" => bookSpine origin (Prod.fst (pairs k)) k h (cards k) count


theorem Status.center (a : Status R x color h K σ h b t z) : z = vacant F := by
  cases a with
  | absent q => exact (q rfl).elim
  | chief _ q => exact q
  | member q => exact (q.diff rfl).elim
  | pair q => exact (q.ne rfl).elim

theorem Status.inside (a : Status R x color h K σ k b 0 z) (r : InCore R h k) :
    localPair z = false ∧ (tag z).1 = 0 := by
  cases a with
  | absent q => contradiction
  | chief _ q => rw [q]; exact ⟨rfl,rfl⟩
  | member q _ y =>
    exact ⟨y.2.resolve_right fun y => Nat.not_lt_zero _ y,Nat.eq_zero_of_le_zero q.first.earlier⟩
  | pair q => exact (q.far r).elim

theorem Flight.enqueue (v : Flight x R x color h K σ b 0 cards pairs 1)
    (s : Stacked R x P) (u : ∀ k : Fin n, Pile.Sums k.val (piles n x k)) :
    Queue x R x color h K σ b 0 cards pairs 1 count date := by
  have m := (printed s.root.data).1
  have z := v.sweep
  refine ⟨v,⟨by rw [m,v.pin], (z.all h).center,?_, fun _ => z.stamped⟩,u,?_⟩
  · intro k y q
    have r := ((z.all k).attached.mp ⟨y,.inl q⟩).1
    exact ⟨by rw [m,(home_iff R _ _).mpr r,v.pin], ((z.all k).inside r).2⟩
  intro k r
  obtain ⟨g,a⟩ := (z.all k).inside r
  suffices t : SameScalars (source x (pairs k).1 k (cards k)) (piles n x k) by
    rw [Recorded,bookSpine,← a]
    exact Spine.initial_run t _
  rw [source,entryPile,ite_eq_right (by simp [g])]
  exact SameScalars.refl _

theorem ident (i : Fin n) : (1 : Matrix (Fin n) (Fin n) F) i = Skew.axis F i := by
  funext j
  simp [Skew.axis,Matrix.one_apply,Pi.single_apply,eq_comm]

theorem vacant_idle (e : ¬ InCore R h k) (q : ¬ White R color k) :
    Wing x R x color h K σ k b 0 (vacant F) i j 1 :=
  .absent e q rfl ⟨rfl,rfl,ident k,rfl⟩

theorem open_arm (u : Ground R x color h K σ) (e : InCore R h k) (f : k ≠ h) :
    Wing x R x color h K σ k b 0
      (fixed (Petal.watch σ color h k px az K D.c 0)) i j 1 := by
  have m : (Petal.watch σ color h k px az K D.c 0).1 = 0 := by
    unfold Petal.watch; split <;> rfl
  refine .member (u.arm e f check_now) e ⟨rfl,.inl rfl⟩
    (fun y => Bool.false_ne_true y |>.elim) ⟨?_,?_⟩
  · simp [armPrice,entryPrice,tag,fixed,localPair,m]
  simp [armRow,mountRow,fixed,localPair,tag,ident,Petal.used]

end NR15.Chamber

