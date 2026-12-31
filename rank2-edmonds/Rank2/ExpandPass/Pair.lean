import Rank2.Internal.PermitLook
import Rank2.Internal.HitPrepare
import Rank2.ExpandPass.Watch
/-! Query either the growth index or the current crossing index.
The pass wire is unchanged. -/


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

variable [DecidableEq K] {t t' : Trail m} {c₁ c₂ : Cause m}

open Forest
variable {W W' : Wire} {x₀ : W K} {y₀ : W' K} {L : Type} {a₁ b₁ : ℝ}

variable {V : Line m → Line m → K} {s₀ : Layout m (k^2)}


def half (d m : ℕ) (b : Bool) : Code (State d m) (Lens.Index m) :=
  if b then .seq .snd .snd else .seq .snd .fst

def readBank (b : Bool) (Y : Lens.Banks m K) : Lens.Index m K :=
  if b then Y.2 else Y.1

def price (m k : ℕ) (ρ : Rates) (e : ℕ) :=
  Layout.Seat.stipend (k^2) + Lens.price ρ.amount (k^2) + Lens.findW m (k^2) e + Lens.extraW (k^2) e

def query (a : Gear d m k) (C : Route m) (i : Fin m) (S : Area m)
    (b : Bool) (E : Finset T) : Watch (State d m) (Option (Fin 2 × T)) :=
  both fun α => withRule (k^2) S C (i,α) fun s θ =>
    focus (.pair (readSeed d m) (half d m b))
      (Lens.ask s θ a.read E)

theorem price_nn (hc : Licensed a₀ ρ) (e : ℕ) : 0 ≤ price m k ρ e := by
  have := hc.pos
  unfold price Lens.price; positivity

theorem query_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (i : Fin m) (hS : S.card ≤ k^2) (b : Bool)
    (hy : Lens.Indexed g ρ.t B V (readBank b Y)) (E : Finset T)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (query a₀ l.flat.toRoute i S b E) (state z B D₂ l R Y)
      (Lens.tells (W:=State d m)
        (Any (fun α => Lens.Success B (l.flat.axis (i,α)) S V E))
        (state z B D₂ l R Y) (2*price m k ρ E.card)) ρ.peak := by
  obtain ⟨P,hr,ht⟩ := hc.read
  have hf : Meets ((Code.pair (readSeed d m) (half d m b)).run (height g)
      (state z B D₂ l R Y)) ((z,B,l.flat.wt),readBank b Y) 0 0 := by
    cases b <;> exact ⟨rfl,le_rfl,le_rfl⟩
  apply both_ok _ (price_nn hc _)
  intro α
  have hq := Lens.ask_ok hr (pad (k^2) S) (Lens.rule l.flat.toRoute (i,α))
    hs.two hs.alphabet hs.core hs.wt ht hy E
  rw [Lens.rule_eq,area_pad hS] at hq
  apply withRule_ok hS
  rw [Lens.Mask.ask_eq]
  apply ((focus_ok hf hq).weaken hc.scan).change
  rintro i y c ⟨hy,hi,hu⟩
  exact ⟨hy,hi,by unfold price; linarith only [hu,Nat.cast_nonneg (α:=ℝ) (Lens.extraW (k^2) E.card)]⟩

def running (m k : ℕ) (ρ : Rates) :=
  2 * (price m k ρ (2*k^2) + (2*k^2*2*65:ℕ))

def budget (m k : ℕ) (ρ : Rates) := 6 + running m k ρ

theorem running_nn (hc : Licensed a₀ ρ) : 0 ≤ running m k ρ := by
  have := price_nn hc (2*k^2)
  unfold running; positivity

theorem running_le : running m k ρ ≤ budget m k ρ := le_add_of_nonneg_left (by norm_num)

theorem budget_nn (hc : Licensed a₀ ρ) : 0 ≤ budget m k ρ :=
  (running_nn hc).trans running_le

theorem grow_running (hS : S.card ≤ k^2) :
    2*price m k ρ (Lens.sites S).card ≤ running m k ρ := by
  rw [Lens.sites_count]
  unfold running
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_add_of_nonneg_right (Nat.cast_nonneg _)))
    (by norm_num)
  unfold price Lens.findW Lens.extraW;gcongr

theorem grow_cost (hS : S.card ≤ k^2) :
    2*price m k ρ (Lens.sites S).card ≤ budget m k ρ := (grow_running hS).trans running_le

theorem cross_cost (hc : Licensed a₀ ρ) (e : ℕ) :
    2*price m k ρ e ≤ ((e:ℝ)+1)*budget m k ρ := by
  have := hc.pos
  have hp : 0 ≤ Layout.Seat.stipend (k^2) + Lens.price ρ.amount (k^2) := by unfold Lens.price; positivity
  have hq : (Lens.findW m (k^2) e:ℝ) ≤ (e+1:ℝ)*Lens.findW m (k^2) (2*k^2) := by
    norm_cast
    unfold Lens.findW
    rw [Nat.mul_left_comm (e+1)]
    gcongr
    rw [Nat.mul_add]
    have hh := Nat.mul_le_mul_left (260*Lens.depth m*(e+1)) (show 1 ≤ 2*k^2+1 by omega)
    ring_nf at *;omega
  have hr : (Lens.extraW (k^2) e:ℝ) ≤ (e+1:ℝ)*Lens.extraW (k^2) (2*k^2) := by
    norm_cast
    unfold Lens.extraW
    rw [Nat.mul_comm (e+1)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (by omega))
  have hu := mul_nonneg (show 0 ≤ (e:ℝ) from by positivity) hp
  have hv := mul_nonneg (show 0 ≤ (e:ℝ)+1 from by positivity)
    (Nat.cast_nonneg (α:=ℝ) (2*k^2*2*65))
  unfold budget running price
  linarith only [hq,hu,hv,hr,Nat.cast_nonneg (α:=ℝ) e]

end Round
end Rank2.Local
