import NR15.Init.Journal

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP


open NR53 NR15.Run NR15.DP Finset Run.Flow Atlas
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z S W P : Type}
  {R V G H : Finset ℕ} {A : Columns F} {K ρ fee ε : ℝ} {B d n k j i : ℕ}
  {chan : Channel F Z} {z : Z} {z₀ z₁ : Z × Hub F} {r r₀ r₁ : Reply F}
  {sens : Sensor F X} {conf : Source.Params} {m : Msg F} {l : List (Msg F)}
open Line
variable {M : Model R V A} {D : Level M} {J : Zone D X}
  {box : Station D Z Y} {p q : Atlas R V A}
namespace Wire

variable {g : UnitGear F S} {a : UnitGear F X} {b : UnitGear F Y} {v : X → S}
  {sys : Net F S g} {s₀ : X}
  {st : Act X (Msg F)}

open Batch (Mode Kernel Driver Params Marks Page channel params delay waitMax markStep pageStep
  marked filled Plan pageGear)
open Pass (UnitA UnitB Feed Cabinet)
variable {core : Kernel F P} {driver : Driver P} {clk : Mode}
  {slack : 0 < ε} {front : Front.State F X} {table : Back.Index F}

variable {marks tips : Mem ℕ} {T : Caps} {u : Pack F X P}
open WP.Front (Book Fit Sync minId)
variable {w : Stock M marks tips} {e : Installed J sens tips}
variable {y : Y}
open Pass (entitled reserveHot loadCost score privateFee)
variable {span cost₀ cost₁ : Widths}
local notation "sys₀" => net sens core d slack u B K ρ


def Running (sys : Net F S g) (k : ℕ) (D : Level M) (r : Reply F)
    (p : Atlas R V A) (f : Caps → ℕ) : Prop :=
  ∃ (Z Y : Type) (chan : Channel F Z) (box : Station D Z Y) (y : Y),
    Works sys k chan (box.see y) r ∧ Safe chan ∧ Behavior chan box ∧ Ready box p y ∧
    ∀ q T, box.budget p q T y ≤ f T

theorem Running.more (a : Running sys (k+8) D r p (fund D j span cost₀))
    (w : Stock M marks tips) (v : Original M p) (e : Installed J sens tips)
    (c : Batch.Correct J (get core driver J))
    (s : Block sys k sens core driver J (init J.cfg marks) (Back.emptyIndex F) d slack)
    (x : Limits sys sens driver J d ε fee) (y : 0 < k)
    (l : Width J span cost₀ cost₁) :
    Running sys k J.top r p (fund J.top (j+1) span cost₁) := by
  obtain ⟨Z,Y,chan,box,a,h,safe,h₀,h₁,h₂⟩ := a
  refine ⟨_,_,wrap sens core driver J sys.width chan,layer J sens box,setup w e a,?_,
    safe.wrap _ _ _ _ _,behavior c h₀ e.seen sens _,h₁.more w e v,?_⟩
  · intro xs m i j v₁ l t path hr ans
    exact h.sectionRun s x y rfl (book w e) path hr ans
  intro q T
  exact (budget_le w e box p q T a).trans ((Nat.add_le_add_right (h₂ q T) _).trans (l.raise T j))

structure Circuit (sens : Sensor F X) (core : Kernel F P) (d : ℕ) (slack : 0 < ε)
    (u : Pack F X P) (B : ℕ) (K ρ : ℝ) (M : Model R V A)
    (marks tips : Mem ℕ) (span : Widths) (steps : ℕ → Level M) (cost : ℕ → Widths) : Prop where
  stock : Stock M marks tips
  initial : Bottom (steps 0)
  conf : u.2.2.1 = M.conf
  width : 0 < B
  drift : (M.scale:ℝ) ≤ ρ
  price : ((Source.load M.conf/M.scale+1:ℕ):ℝ)*ρ + B*((M.conf.1.1:ℝ)+1)+B ≤ K
  route : ∀ j < layers u, ∃ (J : Zone (steps j) X) (driver : Driver P) (fee : ℝ), J.top = steps (j+1) ∧
    Installed J sens tips ∧ Batch.Correct J (get core driver J) ∧
    u.1.2 j = card J (init J.cfg marks) (Back.emptyIndex F) driver ∧
    Limits (net sens core d slack u B K ρ) sens driver J d ε fee ∧
    Width J span (cost j) (cost (j+1))

variable {steps : ℕ → Level M} {cost : ℕ → Widths}
namespace Circuit
variable (t : Circuit sens core d slack u B K ρ M marks tips span steps cost)
include t

theorem base (p : Atlas R V A) :
    Running sys₀ (line u 0) (steps 0) u.2.2.2 p (fund (steps 0) 0 span (cost 0)) := by
  refine ⟨_,_,transducer F M.conf B,origin (steps 0),Log.none F,?_,
    sink_safe _ _,origin_behavior t.initial B,ready0 _ _,?_⟩
  · have v₀ : 0 < u.2.2.1.1.2 := by rw [t.conf];exact M.valid
    have v₁ : (u.2.2.1.1.2:ℝ) ≤ ρ := by rw [t.conf];exact t.drift
    rw [← t.conf]
    intro xs m i j v₁' l r path hr ans
    exact lower (sens:=sens) (core:=core) (d:=d) (slack:=slack) (K:=K) v₀ v₁ t.width
      (by rw [t.conf];exact t.price) path hr ans
  intro q T
  exact (origin_limit _ _ _ _ _).trans ((Nat.le_add_right ..).trans (Nat.le_add_right ..))

theorem chain (v : Original M p) (j : ℕ) (h : j ≤ layers u) :
    Running sys₀ (line u j) (steps j) u.2.2.2 p (fund (steps j) j span (cost j)) := by
  induction j with
  | zero => exact t.base p
  | succ j ih =>
    have l : j < layers u := h
    obtain ⟨J,dr,f,r,e₀,c₀,z,a,b⟩ := t.route j l
    have q : Routed sys₀ (line u (j+1)) sens core (u.1.2 j) d slack := sectionAt l
    rw [z] at q
    have g := ih l.le
    rw [show line u j = line u (j+1)+8 by unfold line;omega] at g
    rw [← r]
    exact g.more t.stock v e₀ c₀ q.block a (by unfold line;omega) b

theorem run (v : Original M p) :
    Running sys₀ 1 (steps (layers u)) u.2.2.2 p
      (fund (steps (layers u)) (layers u) span (cost (layers u))) := by
  have h := t.chain v _ (le_refl _)
  rw [show line u (layers u) = 1 by simp [line]] at h
  exact h
end Circuit

end Wire
end NR15.WP
