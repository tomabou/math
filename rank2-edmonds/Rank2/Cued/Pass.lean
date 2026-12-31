import Rank2.Internal.YardList
import Rank2.Cued.Visit
/-! A pass visits the current groups once and returns a list of
requests. Inspecting an array of owners is included in the price. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

open Finset
open scoped Classical
variable {N t : ℕ} {δ : Fin 2} {i₀ j₀ : Fin m}

namespace Round
open Code Internal
variable {z : Fin d → K} {D₂ : Forest.EntryTable m 2 K}
  {R : Fin (2*m) → Fin (2*m) → Fin (2*m)} {Y : Lens.Banks m K}
  {E E' : Finset (Line m)} {f f' : Jobs m}

variable {a₀ : Gear d m k} {ρ : Rates} {C₀ : Cover m} 

variable {t t' : Trail m} {G G' : Area m}

variable {u₁ u₂ : Roster m}

variable [DecidableEq K] {owner : Fin m → ℕ} {W : Wire} {x₀ : W K}

open Forest
variable {L : Type} {w₀ w₁ : ℝ}


def start (d m : ℕ) : Code (State d m) (Desk d m) :=
  .pair .arg (.tab fun _ : Fin m => .number 0)

theorem start_ok (g : Gauge K) (p : State d m K) :
    Meets ((start d m).run (height g) p) (p,fun _ => 0) (3*m) 0 := by
  have h₁ : Meets ((.arg : Code (State d m) _).run (height g) p) p 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : ∀ _ : Fin m, Meets ((.number 0 : Code (State d m) _).run (height g) p) 0 1 0 :=
    fun _ => ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets h₁ (Code.tab_meets (p:=fun _ : Fin m => .number 0)
      (v:=fun _ : Fin m => 0) h₂)).weaken (by simp [mul_comm]) le_rfl

def pass (a : Gear d m k) (u : Cover m) : Watch (State d m) (Jobs m) :=
  (takeFlow ((Yard.compile u.route).runOn (weights d m))).bind fun plan =>
    (Flow.after (start d m) (walkFrom a u plan.1 plan.2)).bind fun s =>
      Flow.send s.tasks .fst

def Passed (g : Gauge K) (ρ : Rates) (k : ℕ) (z : Fin d → K) (B : Mid m K)
    (D : EntryTable m 2 K) (l : Log m K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m))
    (f : Jobs m) (y : State d m K) (w : ℝ) :=
  f.Valid k B D l ∧ Tight k B D l f ∧
    (∃ Y, y = state z B D l R Y ∧ Lens.pairOK g ρ.t B l f.skip Y) ∧
    w ≤ ((38*m:ℕ):ℝ) + roundBill m k ρ f

theorem pass_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l) (hk : 0 < k)
    (hy : Lens.pairOK g ρ.t B l ∅ Y) (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (pass a₀ l.page) (state z B D₂ l R Y) (Passed g ρ k z B D₂ l R) ρ.peak := by
  obtain ⟨L,hn,he,hf⟩ := Yard.compile_ok hs.clean.valid hs.wt hs.clean.split
  have hd : Meets ((weights d m).run (height g) (state z B D₂ l R Y))
      l.flat.wt 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht := Pays.take (P:=fun plan y w =>
    plan = (l.flat.toRoute.zone,L) ∧ y = state z B D₂ l R Y ∧ w = (35*m:ℕ))
    ((hf.runOn hd).weaken (show 0+35*m ≤ 35*m by omega)
      (show max 0 ρ.h ≤ ρ.peak by
        have := hc.lower
        have h₁ := hc.scan
        unfold Keys.Tree.checkH at h₁
        omega)) ⟨rfl,rfl,rfl⟩
  have hw := walk_ok hc hs hy R hn
  rw [he] at hw
  have hp := hw.after (start_ok g (state z B D₂ l R Y))
  rw [max_eq_right (Nat.zero_le _)] at hp
  unfold pass
  apply ht.bind_same
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  apply hp.bind_same
  rintro u y c ⟨w,⟨hu,⟨Y',v,rfl,hy',_⟩,hb⟩,rfl⟩
  have hf : Meets ((.fst : Code (Desk d m) _).run (height g) (desk z B D₂ l R Y' v))
      (state z B D₂ l R Y') 0 ρ.peak := ⟨rfl,le_rfl,Nat.zero_le _⟩
  apply Pays.send (V:=fun _ : Jobs m => State d m) (i:=u.tasks) hf
  refine ⟨hu.tasks,hu.tight hk,⟨Y',rfl,hy'⟩,?_⟩
  rw [Nat.cast_zero,add_zero]
  push_cast
  linarith only [hb.trans (final_bill hc hs.clean hu)]

end Round
end Rank2.Local
