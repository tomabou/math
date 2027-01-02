import NR15.Tier.TpView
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
variable {G K₀ J : Matrix (Fin n) (Fin n) F} {η : Fin n → F}
  {probe : ℕ → Fin n → F} {k₁ : ℕ} {a : ℕ}
  {u : Small.Screen.Dual.View F}
open NR15.Small.Screen.Dual

theorem safe_of (y : Preserves N (shade n origin) (shade n x))
    (u : Small.Screen.rows origin = a₀) (v : Small.Screen.rows x = a₀) : Safe a₀ N := by
  intro i h j r
  have z := y i j r
  change ((Hubs.side (Front.small n (Small.Screen.rows x))) i =
    (Hubs.side (Front.small n (Small.Screen.rows origin))) j) at z
  simpa [u,v,Hubs.side,h] using z

def EmptyOutside (n : ℕ) (x : Cabinet F) := ∀ i, n ≤ i → x.2 i = blankPile F

theorem emptied (g : Stacked R x P) : EmptyOutside n (hopBack x) :=
  fun _ b => tab_out (blankPile F) (popAt (climb x).2) (g.root.data.length.trans_le b)

theorem stored (r : Good n a₀ lib x.2)
    (g : Stacked R x P) (y : ∀ i, TrueDepth (piles n x i)) (q : EmptyOutside n x) :
    Vault.Stored n a₀ lib x := by
  refine ⟨r,g.root.data.length,?_,q⟩
  intro i
  by_cases e : i < n
  · exact y ⟨i,e⟩
  rw [q i (le_of_not_gt e)]
  exact ⟨Iff.rfl,fun _ t => (Nat.not_lt_zero _ t).elim⟩

structure Stable (n a : ℕ) (x : Cabinet F) : Prop where
  rows : Small.Screen.rows x = a
  empty : EmptyOutside n x
  fresh : Fresh n x
  depths : ∀ i, TrueDepth (piles n x i)
  sums : ∀ i : Fin n, Pile.Sums i.val (piles n x i)
  tight : Tight n x

theorem Stable.next (r : Stable n a₀ x) (w : Look R x P) :
    Stable n a₀ (hopBack x) :=
  ⟨r.rows,emptied w.state,fresh_after w.state.root.data.length,
    StepView.next_depth w r.depths,fun k => w.step_sums k (r.sums k),r.tight.advance r.depths w⟩

theorem Stable.store (r : Stable n a₀ x) (u : Good n a₀ lib x.2)
    (g : Stacked R x P) : Vault.Stored n a₀ lib x :=
  stored u g r.depths r.empty

theorem Stable.sound (r : Stable n a₀ x) (l : Good n a₀ lib x.2)
    (g : Stacked R x P) (v₀ : Saw u x k₁ K₀ J G η probe) :
    Sound (pack lib u) := by
  have e := v₀.current.thin_eq
  constructor
  · change extent lib = Small.Screen.cols u.1.1.1
    rw [e];exact l.size.trans g.root.data.length.symm
  change Vault.rows lib = Small.Screen.rows u.1.1.1
  rw [e];exact l.cut.trans r.rows.symm

end Desk
end NR15.Chamber

