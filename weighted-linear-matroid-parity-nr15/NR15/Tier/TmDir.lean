import NR15.Tier.TmBoard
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

namespace Desk
open NR53.Phys.Uncut
variable {lib : Vault.Library F}
  {panel : Grid F} {v : NR15.Small.Screen.Dual.View F}
set_option maxHeartbeats 700000
variable {B : Board F} {y₀ : ℕ} {u₁ : ℕ} 
  {I : Type*} {T : I → ℝ}

def other (p : Mem ℕ) :=
  scan (fun _ => 0) (fun i m => if p i = i then m else store m (p i) i)

theorem other_at (p : Mem ℕ) (e : p j.val = i.val) (u : i ≠ j)
    (a : ∀ k : Fin n, p k.val = i.val → k = i ∨ k = j) :
    other p n i.val = j.val := by
  suffices w : ∀ m ≤ n, j.val < m → other p m i.val = j.val from w n le_rfl j.isLt
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro y d₀
    change (if p m = m then other p m else store (other p m) (p m) m) i.val = _
    by_cases c : j.val = m
    · subst m
      rw [ite_eq_right (by rw [e]; exact mt Fin.ext u),e,store_same]
    have l := ih (by omega) (by omega)
    split
    · exact l
    next r =>
      have z : i.val ≠ p m := by
        intro q
        rcases a ⟨m,y⟩ q.symm with h|h
        · exact r (q.symm.trans (congrArg Fin.val h).symm)
        exact c (congrArg Fin.val h.symm)
      rw [store,ite_eq_right z,l]

def marked (B : Board F) := Front.scatter (pin B) (range B)
def mate (B : Board F) := other (pin B) (size B)
abbrev Index := Mem Bool × Mem ℕ
def index (B : Board F) : Index := (marked B,mate B)

theorem Exact.white (e : Exact R x color h K B) (k : Fin n) :
    marked B (pin B k.val) = false ↔ White R color k := by
  rw [← Bool.not_eq_true,marked,scatter_at]
  constructor
  · intro y j q
    rw [← e.paint,← Bool.not_eq_true,black,decide_eq_true_eq]
    exact fun z => y ⟨j.val,z,by rw [e.pins,e.pins,(home_iff R _ _).mpr q]⟩
  rintro w₀ ⟨j,z,t⟩
  let i : Fin n := ⟨j,z.trans_le e.le⟩
  have r : Wedge.home R i = Wedge.home R k :=
    Fin.ext ((e.pins i).symm.trans (t.trans (e.pins k)))
  have u : black B i.val = true := decide_eq_true z
  rw [e.paint,w₀ i ((home_iff R _ _).mp r)] at u
  contradiction

theorem Exact.mate (e : Exact R x color h K B) (q : Outer R color h i j) :
    Desk.mate B i.val = j.val := by
  have y : Wedge.home R i = i := q.left
  rw [Desk.mate,e.width]
  apply other_at _ _ q.diff
  · intro k s
    exact q.only _ ((home_iff R _ _).mp (Fin.ext ((e.pins k).symm.trans (s.trans
      (congrArg Fin.val y.symm)))))
  rw [e.pins,(home_iff R _ _).mpr q.right,y]

end Desk
end NR15.Chamber

