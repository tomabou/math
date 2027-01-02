import NR15.Tier.TpPacket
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

def copy (x : Cabinet F) (w : Work F) : Small.Screen.Dual.View F :=
  (((thin x,updateGrid w w.1.1.2.1.1),w.1.1.2.2.1,samples w),
    updateGrid w w.1.1.2.1.2,Small.Screen.cap (Small.Screen.cols x) (Small.Screen.rows x) x)

def Safe (a : ℕ) (N : Matrix (Fin n) (Fin n) F) :=
  ∀ i : Fin n, i.val < a → ∀ j, N i j ≠ 0 → j.val < a

theorem SetUp.grid (r : SetUp n a₀ origin h cards pairs W)
    (q : Queue origin R x color h K σ b t₀ cards pairs N times₀ date₀)
    (v : Safe a₀ N)
    (d : Depicts a₀ (transport G J) (G *ᵥ η) panel) :
    Depicts a₀ (transport (N*G) J) ((N*G) *ᵥ η) (updateGrid W panel) := by
  have y := r.transformed q
  have l := r.old.cut
  rw [← transport_comp,← Matrix.mulVec_mulVec]
  rw [← l] at d v ⊢
  exact y.grid d r.limit v

theorem SetUp.saw (r : SetUp n a₀ origin h cards pairs W)
    (q : Queue origin R x color h K σ b t₀ cards pairs N times₀ date₀)
    (y : Safe a₀ N)
    (v₀ : Saw u origin k₁ K₀ J G η probe)
    (data : W.1.1.2 = ((u.1.1.2,u.2.1),u.1.2))
    (m : Small.Screen.rows origin = a₀)
    (v₁ : Small.Screen.rows x = a₀)
    (c : Small.Screen.Bounded x) :
    Saw (copy x W) x k₁ K₀ J (N*G) η probe := by
  have p := v₀.current.panel
  have t := v₀.raw
  rw [m] at p t
  refine ⟨⟨rfl,c,?_,?_,?_⟩,?_,rfl⟩
  · dsimp only [copy]
    rw [data]
    exact v₀.current.count
  · dsimp only [copy]
    rw [v₁,data]
    exact r.grid q y p
  · intro i e
    rw [← Matrix.mulVec_mulVec]
    exact (r.transformed q).sample r.limit
      (by rw [data];exact e.trans_eq v₀.current.count.symm)
      (by rw [data];exact v₀.current.bank i e)
  dsimp only [copy]
  rw [v₁,data]
  exact r.grid q y t

theorem SetUp.finish_eq (r : SetUp n a₀ origin h cards pairs W)
    (q : Queue origin R x color h K σ b t₀ cards pairs N times₀ date₀)
    (g : Stacked R x P) (f : Fresh n x) (e : Desk.Timed origin x t₀)
    (p : Depicts a₀ K D.c (updateGrid W W.1.1.2.1.1)) :
    Desk.finish W = Vault.pack (Desk.renew W) (copy x W) := by
  dsimp only [Desk.finish]
  rw [r.packet_eq q g f e p]
  rfl

end Desk
end NR15.Chamber

