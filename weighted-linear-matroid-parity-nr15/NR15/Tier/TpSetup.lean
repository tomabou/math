import NR15.Tier.ToLaunch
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

open Vault
variable {W : Work F} {a₀ : ℕ}
local notation "times₀" => Clock.count (times W)
local notation "date₀" => Prod.snd (times W)
local notation "t₀" => atTime W

structure Fresh (n : ℕ) (x : Cabinet F) : Prop where
  pin : ∀ i, n ≤ i → x.1.1.1.1.2.1 i = 0
  price : ∀ i, n ≤ i → x.1.1.1.2 i = 0
  term : ∀ i, n ≤ i → x.1.1.1.1.2.2.2 i = 0

theorem fresh_after (e : Small.Screen.cols x = n) : Fresh n (hopBack x) := by
  have h (i : ℕ) (s : n ≤ i) := e.trans_le s
  exact ⟨fun i s => tab_out _ (fromPin _ _) (h i s),
    fun i s => tab_out 0 (fun j => x.1.1.1.2 j + (elapsed x : ℤ)*rateAt (contact x) j) (h i s),
    fun i s => tab_out 0 (undoRow _ _ _) (h i s)⟩

structure SetUp (n a : ℕ) (origin : Cabinet F) (h : Fin n)
    (cards : Fin n → Agenda F) (pairs : Fin n → Fin n × Fin n) (W : Work F) : Prop where
  old : Good n a (bookLib W) origin.2
  center : rootAt W = h.val
  limit : total W = n
  pin : ∀ k : Fin n, pins W k.val = (currentPin n origin k).val
  packet : headAt W = (thin origin).1
  coded : Coded n cards pairs W.2.1
  stamps : Clock.count (times W) (atTime W) ≤ 2*n

theorem setup (v₀ : Vault.Stored n a₀ lib origin)
    (g : Stacked R origin P) (r : v.1.1.1 = thin origin)
    (q : Chart n cards pairs cap W.2)
    (u : W.1 = (Vault.pack lib v,h.val)) :
    SetUp n a₀ origin h cards pairs W := by
  have e : bookLib W = lib := by rw [bookLib,u];rfl
  have y : headAt W = (thin origin).1 := by rw [headAt,u];dsimp only [pack];rw [r]
  refine ⟨e.symm ▸ v₀.good,congrArg Prod.snd u,q.coded.width,?_,y,q.coded,q.bound⟩
  intro k
  rw [pins,y,(printed g.root.data).1]
  exact g.root.data.hub _

theorem SetUp.table (r : SetUp n a₀ origin h cards pairs W) (k : Fin n) :
    cardsAt W k.val = cards k ∧ leftAt W k.val = (pairs k).1.val ∧
      rightAt W k.val = (pairs k).2.val := by
  simp only [cardsAt,leftAt,rightAt,r.coded.atIndex,and_self]

theorem SetUp.transformed (r : SetUp n a₀ origin h cards pairs W)
    (q : Queue origin R x color h K σ b t₀ cards pairs N times₀ date₀) :
    Transform n N W := by
  constructor
  intro k
  obtain ⟨e,i,j⟩ := r.table k
  exact ⟨_,_,_,i,j,r.center,by rw [e];exact q.flight.row_eq k⟩

theorem SetUp.flew (r : SetUp n a₀ origin h cards pairs W)
    (q : Queue origin R x color h K σ b t₀ cards pairs N times₀ date₀)
    (g : Stacked R x P) :
    Good n a₀ (renew W) x.2 := by
  apply r.old.next
  intro i e
  let k : Fin n := ⟨i,e⟩
  change Valid _ _ _ (visit W k.val) (piles n x k)
  rw [visit,office,submit]
  dsimp only
  rw [r.center,r.pin,(r.table _).1,(r.table _).2.1]
  exact q.fly g r.old r.stamps k

end Desk
end NR15.Chamber

