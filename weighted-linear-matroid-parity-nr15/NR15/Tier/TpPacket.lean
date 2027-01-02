import NR15.Tier.TpSetup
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

theorem tabs {α : Type} {z : α} {f g : Mem α} {m : ℕ}
    (q : m = n) (a : ∀ k : Fin n, f k.val = g k.val)
    (b : ∀ i, n ≤ i → g i = z) :
    tab z m f = g := by
  subst m
  funext i
  by_cases e : i < n
  · exact (tab_in _ _ e).trans (a ⟨i,e⟩)
  exact (tab_out _ _ (le_of_not_gt e)).trans (b i (le_of_not_gt e)).symm

theorem SetUp.pin_eq (r : SetUp n a₀ origin h cards pairs W)
    (q : Queue origin R x color h K σ b t₀ cards pairs N times₀ date₀)
    (g : Stacked R x P) (f : Fresh n x) :
    tab 0 (total W) (pivotAt W) = x.1.1.1.1.2.1 := by
  apply tabs r.limit _ f.pin
  intro k
  rw [pivotAt,r.center,(r.table k).1,(r.table k).2.1,r.pin,g.root.data.hub]
  change _ = (Wedge.home R k).val
  rw [q.flight.pin_eq g]
  simp only [newPin,active_iff,decide_eq_true_eq,Fin.val_inj]
  split_ifs <;> rfl

theorem SetUp.fee_eq (r : SetUp n a₀ origin h cards pairs W)
    (q : Queue origin R x color h K σ b t₀ cards pairs N times₀ date₀)
    (f : Fresh n x) :
    tab 0 (total W) (feeAt W) = x.1.1.1.2 := by
  apply tabs r.limit _ f.price
  intro k
  rw [fee_formula,r.center,(r.table k).1,prices,r.packet]
  simp only [Fin.val_inj]
  exact (q.flight.price k).symm

structure Timed (origin x : Cabinet F) (t : ℕ) : Prop where
  size : origin.1.1.1.1.1 = x.1.1.1.1.1
  root : origin.1.1.2.1-t = x.1.1.2.1
  left : leftTime origin - t = leftTime x

theorem Timed.start (x : Cabinet F) : Timed x x 0 := ⟨rfl,by simp,by simp⟩

theorem Timed.next (e : Timed origin x t) :
    Timed origin (hopBack x) (t+elapsed x) := by
  refine ⟨e.size,?_,?_⟩
  · change _ = x.1.1.2.1-elapsed x
    rw [← e.root,Nat.cast_add,sub_add_eq_sub_sub]
  change _ = leftTime x - elapsed x
  rw [← e.left,Nat.sub_add_eq]

theorem SetUp.packet_eq (r : SetUp n a₀ origin h cards pairs W)
    (q : Queue origin R x color h K σ b t₀ cards pairs N times₀ date₀)
    (g : Stacked R x P) (f : Fresh n x) (e : Timed origin x t₀)
    (u : Depicts a₀ K D.c panel) :
    nextPacket W panel = (thin x).1 := by
  have a : tab 0 (total W) (fun k => panel 0 (k+1)) = x.1.1.1.1.2.2.2 :=
    tabs r.limit (fun i => (u.source _).trans (g.root.data.input _).symm) f.term
  rw [nextPacket]
  rw [r.pin_eq q g f,r.fee_eq q f,a,r.packet]
  dsimp only [thin,thinPacket,thinData]
  have m := e.left
  unfold leftTime at m
  rw [e.size,e.root,m]

end Desk
end NR15.Chamber

