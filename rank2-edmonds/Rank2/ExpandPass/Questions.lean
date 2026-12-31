import Rank2.Internal.PermitProbe

/-! Two-axis probes with the common price used by pass accounting. -/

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


def grow (a : Gear d m k) (C : Route m) (i : Fin m) (S : Area m) :=
  question a C i S false Lens.within

def check (a : Gear d m k) (p : Cover m) (i : Fin m) (S : Area m) :=
  question a p.route i S true (fun _ => Lens.owner p i)

def last (a : Gear d m k) (C : Route m) (i : Fin m) (S : Area m) :
    Watch (State d m) (Option (Fin 2 × Fin 2)) :=
  both fun α => withRule (k^2) S C (i,α) fun s θ =>
    focus (.pair (readSeed d m) (terminal d m))
      (Lens.endTest s θ a.read (Fin 2))

def Goes (B : Mid m K) (H : Flat m K) (i : Fin m) (S : Area m) :=
  Any fun α => Lens.Success B (H.axis (i,α)) S (Lens.dormant H.toRoute K) (Lens.sites S)
def Passes (B : Mid m K) (l : Log m K) (i : Fin m) (S : Area m) (E : Finset T) :=
  Any fun α => Lens.Success B (l.flat.axis (i,α)) S
    (Lens.enabled l (l.page.active \ E)) (l.page.own i)

theorem grow_core_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (i : Fin m) (hS : S.card ≤ k^2) (hy : Lens.pairOK g ρ.t B l E Y)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (grow a₀ l.flat.toRoute i S) (state z B D₂ l R Y)
      (Lens.tells (W:=State d m) (Goes B l.flat i S) (state z B D₂ l R Y)
        (running m k ρ)) ρ.peak :=
  adjust (question_ok hc hs i hS false (Y:=Y) hy.1 (Lens.sites S) (p:=Lens.within)
    (fun s he e => by rw [← he];exact Lens.within_ok ..) R)
    (fun _ hh => hh) (grow_running hS) le_rfl

theorem grow_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (i : Fin m) (hS : S.card ≤ k^2) (hy : Lens.pairOK g ρ.t B l E Y)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (grow a₀ l.flat.toRoute i S) (state z B D₂ l R Y)
      (Lens.tells (W:=State d m) (Goes B l.flat i S) (state z B D₂ l R Y)
        (budget m k ρ)) ρ.peak :=
  adjust (grow_core_ok hc hs i hS hy R) (fun _ hh => hh) running_le le_rfl

theorem check_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (i : Fin m) (hS : S.card ≤ k^2) (hy : Lens.pairOK g ρ.t B l E Y)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (check a₀ l.page i S) (state z B D₂ l R Y)
      (Lens.tells (W:=State d m) (Passes B l i S E) (state z B D₂ l R Y)
        (((l.page.own i).card+1:ℝ)*budget m k ρ)) ρ.peak :=
  adjust (question_ok hc hs i hS true (Y:=Y) hy.2 (l.page.own i)
    (p:=fun _ => Lens.owner l.page i) (fun _ _ e =>
      Lens.owner_ok hs.clean.valid (fun j => (hs.wt j).trans hc.lower) i e) R)
    (fun _ hh => hh) (cross_cost hc _) le_rfl

theorem last_core_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (i : Fin m) (hS : S.card ≤ k^2) (Y : Lens.Banks m K)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (last a₀ l.flat.toRoute i S) (state z B D₂ l R Y)
      (Lens.tells (W:=State d m) (Any (fun α => Lens.Verdict B D₂ (l.flat.axis (i,α)) S))
        (state z B D₂ l R Y) (running m k ρ)) ρ.peak := by
  obtain ⟨P,hr,ht⟩ := hc.read
  have hf : Meets ((Code.pair (readSeed d m) (terminal d m)).run (height g)
      (state z B D₂ l R Y)) ((z,B,l.flat.wt),D₂) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hn : 0 ≤ price m k ρ (2*k^2) + ((2*k^2*2*65:ℕ):ℝ) :=
    add_nonneg (price_nn hc _) (Nat.cast_nonneg _)
  apply both_ok _ hn
  intro α
  have hq := Lens.end_ok hr (pad (k^2) S) (Lens.rule l.flat.toRoute (i,α))
    hs.two hs.alphabet hs.core hs.wt ht hs.right
  rw [Lens.rule_eq,area_pad hS,Fintype.card_fin] at hq
  apply withRule_ok hS
  rw [Lens.Mask.end_eq]
  apply ((focus_ok hf hq).weaken hc.scan).change
  rintro i y c ⟨hy,hi,hu⟩
  exact ⟨hy,hi,by unfold price; linarith only [hu,Nat.cast_nonneg (α:=ℝ) (Lens.findW m (k^2) (2*k^2)),
      Nat.cast_nonneg (α:=ℝ) (Lens.extraW (k^2) (2*k^2))]⟩

theorem last_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (i : Fin m) (hS : S.card ≤ k^2) (Y : Lens.Banks m K)
    (R : Fin (2*m) → Fin (2*m) → Fin (2*m)) :
    Pays g (last a₀ l.flat.toRoute i S) (state z B D₂ l R Y)
      (Lens.tells (W:=State d m) (Any (fun α => Lens.Verdict B D₂ (l.flat.axis (i,α)) S))
        (state z B D₂ l R Y) (budget m k ρ)) ρ.peak :=
  adjust (last_core_ok hc hs i hS Y R) (fun _ hh => hh) running_le le_rfl

end Round
end Rank2.Local
