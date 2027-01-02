import NR15.Tier.TiQueue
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


theorem Queue.pin (v : Queue origin R x color h K σ b t cards pairs N count date)
    (a : Fire w color h) (e : w.guide.point k = h) (y : Dates cards goal count date)
    (f₀ : t ≤ goal) :
    (Wedge.home R k).val = Spine.oldPin slot₀ (count t) := by
  by_cases m : InCore R h k
  · have j : Wedge.home R k = h := (congrArg R.hub m).trans v.flight.pin
    rw [j]
    change h.val = if count t = count (tag (cards k)).1 then
      entryPin (cards k) (id₀).val (currentPin n origin k).val else h.val
    split
    next p =>
      by_cases q : k = h
      · subst k
        rw [v.stock.leader,v.stock.root];rfl
      exact (split_first v.stock y (((v.flight.sweep.all k).attached).mpr ⟨m,q⟩) f₀ p).symm
    rfl
  obtain ⟨_,_,u,k₀⟩ := entered_pair (v.flight.axes _) a e m
  change _ = if count t = count (tag (cards k)).1 then
      entryPin (cards k) (id₀).val (currentPin n origin k).val else h.val
  rw [u.entry k₀,ite_eq_left rfl,u.pin,entryPin,ite_eq_left u.history.1]

theorem Queue.action (v : Queue origin R x color h K σ b t cards pairs N count date)
    (a : Fire w color h) (e : w.guide.point k = h) :
    (¬Stamp cards t → payment (tag (cards k)) t = 0) ∧
    used (tag (cards k)) (t+d) = used (tag (cards k)) t + payment (tag (cards k)) t := by
  by_cases r : k = h
  · subst k
    rw [v.stock.root]
    simp [tag,vacant,payment,used,Petal.signal,scheduled]
  have p := v.flight.sweep.all k
  have q := (p.enters a).mpr ⟨e,r⟩
  exact ⟨fun m => no_stamp m q.1,((p.charged q).delay a e).move⟩

theorem Queue.next (v : Queue origin R x color h K σ b t cards pairs N count date)
    (a : Fire w color h) (g : Ground ry (hopBack x) color h (twist M K) σ) (r : t+d < b)
    (y : Dates cards goal count date) (f₀ : t+d ≤ goal) :
    Queue origin ry (hopBack x) color h (twist M K) σ b (t+d) cards pairs (M*N) count date := by
  refine ⟨v.flight.next a g r,v.stock,fun k => w.step_sums k (v.sums k),?_⟩
  intro k m
  have u := v.flight.sweep
  have e := a.joined.mp m
  have p := v.started a e
  have j := y.jump u a v.stock.marked r f₀
  have z : t < goal := (Nat.lt_add_of_pos_right w.pos).trans_le f₀
  obtain ⟨l,q⟩ := v.action a e
  rw [Recorded,u.stored a e,v.flight.coeff a e,v.pin a e y z.le]
  unfold Recorded at p
  exact p.go y z j l q _

end NR15.Chamber
