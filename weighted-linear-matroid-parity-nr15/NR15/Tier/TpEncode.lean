import NR15.Tier.TpStable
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
variable {L₀ : Matrix (Fin n) (Fin n) F} {home₀ : Fin n → Fin n}
  {M₀ : (Fin n → F) →ₗ[F] (Fin n → F)}

theorem external (q : Uncut L₀ home₀ (piles n x) (Wedge.home R) D.B K M₀) :
    Petal.Panel rx K D.B := by
  intro i j z
  exact (q.exterior ((home_iff R i j).not.mpr z)).symm

def plan (lib : Library F) (u : Small.Screen.Dual.View F) (k cap : ℕ) :=
  prepare ((Vault.pack lib u,k),cap)

theorem Stable.encode (e : Stable n a₀ x) (l : Good n a₀ lib x.2)
    (v₀ : Saw u x k₁ K₀ J G η probe) (r : D.c = G *ᵥ η)
    (p : Petal.Panel rx (transport G K₀) D.B)
    (y : ∀ i : Fin n, decide (i.val < a₀) = color i)
    (a : Ready w color h) (d : Wedge.home R h = h)
    (c : Exterior rx color h) (f : Handle rx color h σ)
    (b₀ : 0 < cap) (m : W = plan lib u h.val cap) :
    ∃ τ cards pairs, Chart n cards pairs cap W.2 ∧ SetUp n a₀ x h cards pairs W ∧
      Queue x R x color h (transport G K₀) τ (leftTime x+1) 0 cards pairs 1 times₀ date₀ := by
  have g := w.state
  have s := e.store l g
  have m₀ : Vault.Stored n (Small.Screen.rows x) lib x := by rw [e.rows];exact s
  have z := exact_make (h:=h) (color:=color) m₀ g v₀.current.thin_eq
    (show Depicts (Small.Screen.rows x) (transport G K₀) D.c u.1.1.2 from
      r.symm ▸ v₀.current.panel)
    (fun i => by rw [e.rows];exact y i)
  have y₀ : shade n x = color := by
    funext i
    rw [← y,← e.rows]
    change Hubs.side (Front.small n (Small.Screen.rows x)) i = _
    simp [Hubs.side]
  have b : Ground R x color h (transport G K₀) σ :=
    ⟨e.tight,e.depths,p,f,by rw [← y₀];exact g.root.data.color,by rw [← y₀];exact g.root.data.mono⟩
  obtain ⟨τ,cards,pairs,o,q⟩ := z.encode b d g c e.sums
  subst W
  have t := o.arranged (Nat.zero_lt_of_lt h.isLt) b₀
  exact ⟨τ,cards,pairs,t,setup s g v₀.current.thin_eq t rfl,q _ _⟩

theorem finish_ok (g : Stacked R x P) (l : Stable n a₀ x)
    (v₀ : Saw u origin k₁ K₀ J G η probe)
    (m : W = plan lib u h.val cap)
    (r : SetUp n a₀ origin h cards pairs W)
    (q : Queue origin R x color h (transport (N*G) K₀) σ b t₀ cards pairs N times₀ date₀)
    (a : D.c = (N*G) *ᵥ η)
    (y : Preserves N (shade n origin) (shade n x))
    (e : Desk.Timed origin x t₀)
    (c : Small.Screen.Bounded x) :
    Good n a₀ (Desk.renew W) x.2 ∧
    Saw (copy x W) x k₁ K₀ J (N*G) η probe ∧
    Desk.launch ((Vault.pack lib u,h.val),cap) = pack (Desk.renew W) (copy x W) := by
  have d : Small.Screen.rows origin = a₀ :=
    (congrArg Prod.snd e.size).trans l.rows
  have h₀ := safe_of y d l.rows
  have e₀ : W.1.1.2 = ((u.1.1.2,u.2.1),u.1.2) := by rw [m];rfl
  have v := r.saw q h₀ v₀ e₀ d l.rows c
  refine ⟨r.flew q g,v,?_⟩
  change finish (plan lib u h.val cap) = _
  rw [← m]
  apply r.finish_eq q g l.fresh e
  rw [← l.rows,a]
  exact v.current.panel

end Desk
end NR15.Chamber

