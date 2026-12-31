import Rank2.Internal.YardRoom
import Rank2.ExpandPass.Update

/-! Terminal failure, crossing or a retained group. The branch
which edits a bank pays for that edit explicitly. -/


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


def judge (a : Gear d m k) (u : Cover m) (i : Fin m) (S : Area m)
    (E : Finset T) : Watch (State d m) (Option (Jobs m)) :=
  (check a u i S).bind fun e =>
    match e with
    | none => Flow.label none
    | some (_,r) => Flow.send (some (ban u i S r)) (mute a u E r)

def decideTrail (a : Gear d m k) (u : Cover m) (i : Fin m) (S : Area m)
    (E : Finset T) : Watch (State d m) (Option (Jobs m)) :=
  (Yard.room k S).bind fun b => if b then
    (last a u.route i S).bind fun e =>
      match e with
      | none => judge a u i S E
      | some _ => Flow.label (some (Jobs.stop i S))
  else Flow.label none

def consult (k : ℕ) (ρ : Rates) (u : Cover m) (i : Fin m) :=
  ((u.own i).card+1:ℝ)*budget m k ρ

def due (k : ℕ) (ρ : Rates) (u : Cover m) (i : Fin m) :=
  budget m k ρ + consult k ρ u i

def Decided (g : Gauge K) (ρ : Rates) (k : ℕ) (z : Fin d → K) (B : Mid m K)
    (D : EntryTable m 2 K) (l : Log m K) (R : Fin (2*m) → Fin (2*m) → Fin (2*m))
    (Y : Lens.Banks m K) (i : Fin m) (S : Area m) (E : Finset T) (r : ℝ) :
    Option (Jobs m) → State d m K → ℝ → Prop
  | none,y,c => y = state z B D l R Y ∧
    (S.card < k^2 → Clear B D l E i S) ∧ c ≤ r
  | some f,y,c => Solo k B D l i E f ∧
    (∃ Y', y = state z B D l R Y' ∧ Lens.pairOK g ρ.t B l (E ∪ f.skip) Y') ∧
      c ≤ r + Lens.fixW m ρ.sort

theorem judge_ok (hc : Licensed a₀ ρ) (hs : SetUp g ρ z B D₂ l)
    (hy : Lens.pairOK g ρ.t B l E Y) (R : Fin (2*m) → Fin (2*m) → Fin (2*m))
    (hp : Pocket l.flat.toRoute i S) (hS : S.card < k^2)
    (he : Exhausted B l.flat i S) (ht : Terminal B D₂ l.flat i S) :
    Pays g (judge a₀ l.page i S E) (state z B D₂ l R Y)
      (Decided g ρ k z B D₂ l R Y i S E (consult k ρ l.page i)) ρ.peak := by
  unfold judge
  apply (check_ok hc hs i hS.le hy R).bind_same
  rintro (_|⟨α,r⟩) y w ⟨rfl,hp',hw⟩
  · apply Pays.label
    exact ⟨rfl,fun _ => ⟨hp,he,ht,Lens.on_none hp'⟩,by rw [add_zero];exact hw⟩
  obtain ⟨hb,he'⟩ := ban_ok hc hs hp hS.le (α:=α) (e:=r) hp'
  obtain ⟨Y',hY',ht'⟩ := mute_ok hc hs hy r R
  apply Pays.send (V:=fun _ : Option (Jobs m) => State d m) (i:=some (ban l.page i S r)) hY'
  exact ⟨hb,⟨Y',rfl,by rw [he'];exact ht'⟩,add_le_add hw le_rfl⟩

theorem consult_nn (hc : Licensed a₀ ρ) (u : Cover m) (i : Fin m) :
    0 ≤ consult k ρ u i := mul_nonneg (by positivity) (budget_nn hc)

end Round
end Rank2.Local
