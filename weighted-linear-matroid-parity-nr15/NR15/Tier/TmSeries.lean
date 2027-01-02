import NR15.Tier.TmBill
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

abbrev Series (F : Type) := ℕ × Mem (Row F)
def empty (F : Type) [Field F] : Row F := (vacant F,0,0)
def record (B : Board F) (E : Index) (u : Route) :=
  tab (empty F) (size B) (write B E u)

def book (B : Board F) : Series F :=
  (size B,record B (index B) (Desk.route B (index B)))

structure Coded (n : ℕ) (cards : Fin n → Agenda F)
    (pairs : Fin n → Fin n × Fin n) (S : Series F) : Prop where
  width : S.1 = n
  atIndex : ∀ k : Fin n,
    S.2 k.val = (cards k,(pairs k).1.val,(pairs k).2.val)

theorem Exact.encode (e : Exact R x color h K B)
    (q : Ground R x color h K σ) (r : Wedge.home R h = h) (s : Stacked R x P)
    (c : Exterior rx color h) (u : ∀ k : Fin n, Pile.Sums k.val (piles n x k)) :
    ∃ σ cards pairs, Coded n cards pairs (book B) ∧
      ∀ count date, Queue x R x color h K σ (leftTime x+1) 0 cards pairs 1 count date := by
  obtain ⟨τ,l,m⟩ := e.locate q.panel c r q.handle
  have w : Ground R x color h K τ := ⟨q.tight,q.depths,q.panel,l,q.graded,q.mono⟩
  let f := write B (index B) (Desk.route B (index B))
  choose i j z a using e.entry m w r s c
  refine ⟨τ,fun k => (f k.val).1,fun k => (i k,j k),⟨e.width,?_⟩,fun _ _ =>
    Flight.enqueue ⟨w,ident _,r,by simp,a⟩ s u⟩
  intro k
  change tab (empty F) (size B) f k.val = _
  rw [tab_in _ _ (k.isLt.trans_eq e.width.symm)]
  exact Prod.ext rfl (z k)

def fee (B : Board F) := ((size B+1:ℕ):ℝ) * ((range B+1:ℕ):ℝ)
theorem room (B : Board F) :
    1 ≤ fee B ∧ (size B : ℝ) ≤ fee B ∧ (range B : ℝ) ≤ fee B := by
  unfold fee;push_cast
  exact ⟨one_le_mul_of_one_le_of_one_le (by simp) (by simp),
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp)),
    (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (by simp))⟩

theorem pay_record (a : I → Board F × Index × Route) :
    Paid F a (fun i => record (a i).1 (a i).2.1 (a i).2.2) (fun i => fee (a i).1) := by
  let T := fun i => fee (a i).1
  let u := fun i => ((range (a i).1+1 : ℕ):ℝ)
  have l : Budget T := fun i => (room _).1
  have v : Budget u := fun i => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have z : Fixed F (fun _ : Board F × Index × Route => empty F) := by wireStep
  have d₀ : Fixed F (fun a : Board F × Index × Route => size a.1) := by wireStep
  refine Paid.tabulate (n:=fun i => size (a i).1) (U:=u) l v 1 ?_
    (d₀.paid a l) (z.paid a l) (pay_write _ (fun j => v j.1) (fun _ => le_rfl))
  intro i
  rw [Nat.cast_one,one_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ _)) (by positivity)

theorem pay_book (a : I → Board F) : Paid F a (fun i => book (a i)) (fun i => fee (a i)) := by
  let T := fun i => fee (a i)
  have l : Budget T := fun i => (room _).1
  have z := Paid.input (F:=F) (a:=a) (T:=T)
  have v := pay_index a l (fun _ => (room _).2.1) (fun _ => (room _).2.2)
  have w := (z.pair v).seq (pay_route _ l (fun _ => (room _).2.1))
  have d₀ : Fixed F (fun a : Board F => size a) := by wireStep
  exact (d₀.paid a l).pair ((z.pair (v.pair w)).seq (pay_record _))

end Desk
end NR15.Chamber

