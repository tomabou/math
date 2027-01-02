import NR15.Tier.TmMerge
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

namespace Desk
open NR53.Phys.Uncut
variable {lib : Vault.Library F}
  {panel : Grid F} {v : NR15.Small.Screen.Dual.View F}
set_option maxHeartbeats 700000
variable {B : Board F} {y₀ : ℕ} {u₁ : ℕ} 
  {I : Type*} {T : I → ℝ}
variable {route₀ : Route} {idx : Index}
local notation "cx" => eqRow D (Prod.fst (Prod.fst x))
local notation "bx" => Family.B (trimmed D (Prod.snd (Prod.fst (Prod.fst (Prod.fst x)))))
local notation "seed₀" => initial B (Fin.val i) (Fin.val j)
local notation "rows₀" => list B route₀ (Fin.val i) (Fin.val j)

def path (B : Board F) (u : Route) (i j : ℕ) :=
  file (NR15.Solo.route (list B u i j) (initial B i j) (limit B)) 6

def draft (B : Board F) (u : Route) (k i j : ℕ) :=
  sheet u.1 (decide (k = i)) (path B u i j) (send B i j)
    (price B (hub B)) (sourceAt B (hub B))

abbrev Row (F : Type) := Agenda F × ℕ × ℕ

def write (B : Board F) (E : Index) (u : Route) (k : ℕ) : Row F :=
  if aside B E k then
    let i := pin B k
    let j := E.2 i
    (draft B u k i j,i,j)
  else (if relevant B k then fixed (timer B u k) else vacant F,k,k)

def Entry (R : Hubs D H) (x : Cabinet F) (color : Fin n → Bool) (h : Fin n)
    (K : Matrix (Fin n) (Fin n) F) (σ : Option (Fin n × Fin n))
    (k : Fin n) (b : ℕ) (y : Row F) :=
  ∃ i j : Fin n, y.2 = (i.val,j.val) ∧ Wing x R x color h K σ k b 0 y.1 i j 1

theorem Exact.draft_eq (e : Exact R x color h K B) (m : Matches σ route₀) :
    draft B route₀ k.val i.val j.val =
      report σ (decide (k.val = i.val)) rows₀ seed₀ (leftTime x + 1)
        (send B i.val j.val) (px h - (0:ℕ)) (D.c h) := by
  simp only [draft,path,report,e.time,e.chief,e.term,e.cost,m.1,Nat.cast_zero,sub_zero]

theorem pair_choice (a : k = i ∨ k = j) : k = chooseAx (decide (k.val = i.val)) i j := by
  rcases a with rfl|rfl
  · simp [chooseAx]
  simp [chooseAx,Fin.ext_iff]

theorem Exact.fill (e : Exact R x color h K B) (m : Matches σ route₀)
    (q : Ground R x color h K σ) (r : Wedge.home R h = h) (s : Stacked R x P)
    (u : Outer rx color h i j) (a : k = i ∨ k = j) :
    Wing x R x color h K σ k (leftTime x+1) 0 (draft B route₀ k.val i.val j.val) i j 1 := by
  rw [e.draft_eq m]
  have g := e.side m q r u
  refine .pair ⟨g,rfl,_,_,_,pair_choice a,Visit.seed (g.solid s),e.sender,rfl⟩ ?_ ?_
  · simp [ray,initial,Solo.left,ident]
  simp [ray,initial,Solo.right,ident]

theorem Exact.entry (e : Exact R x color h K B) (m : Matches σ route₀)
    (q : Ground R x color h K σ) (r : Wedge.home R h = h) (s : Stacked R x P)
    (c : Exterior rx color h) (k : Fin n) :
    Entry R x color h K σ k (leftTime x+1) (write B (index B) route₀ k.val) := by
  rw [write]
  split
  next v =>
    obtain ⟨l,o⟩ := (e.outer r).mp v
    obtain ⟨i,j,u,a⟩ := c k o l
    have z := e.partner (underlying x u) a
    change Entry _ _ _ _ _ _ _ _ (draft B route₀ _ _ (Desk.mate B _),_,Desk.mate B _)
    rw [z.2,z.1]
    exact ⟨_,_,rfl,e.fill m q r s u a⟩
  next v =>
    refine ⟨k,k,rfl,?_⟩
    have y : relevant B k.val = true ↔ InCore R h k ∧ k ≠ h := by
      rw [relevant,Bool.and_eq_true,decide_eq_true_eq,e.same r,e.chief,Bool.not_eq_true',
        decide_eq_false_iff_not,← Fin.ext_iff]
    dsimp only
    rw [e.timer_eq m q.handle]
    split
    next z => exact open_arm q (y.mp z).1 (y.mp z).2
    next z =>
      by_cases f : k = h
      · exact .chief f rfl
      have a : ¬InCore R h k := fun l => z (y.mpr ⟨l,f⟩)
      exact vacant_idle a (fun o => v ((e.outer r).mpr ⟨o,a⟩))

end Desk
end NR15.Chamber

