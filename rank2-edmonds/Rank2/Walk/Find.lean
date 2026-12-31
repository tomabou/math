import Rank2.Online.Address
import Rank2.Walk.Extend
/-! Search the occupied sites first. The linear scan for the exact
owner is performed and paid for only upon finding an occupied site. -/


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

open Large Large.Flow


def busy (i : Fin m) : Code (Owners m) Flag := .le (.number 1) (.atIdx .arg i)

def names (i j : Fin m) : Code (Owners m) Flag :=
  Large.Tests.both (.le (.atIdx .arg i) (.number (j.val+1)))
    (.le (.number (j.val+1)) (.atIdx .arg i))

theorem busy_ok (g : Gauge K) (v : Fin m → ℕ) (i : Fin m) :
    Large.Tests (busy i) (height g) v (1 ≤ v i) 4 0 :=
  ⟨_,decide_eq_true_iff,⟨rfl,le_rfl,le_rfl⟩⟩

theorem names_ok (g : Gauge K) (v : Fin m → ℕ) (i j : Fin m) :
    Large.Tests (names i j) (height g) v (v i = j.val+1) 10 0 := by
  have h₁ : Meets ((.atIdx .arg i : Code (Owners m) Index).run (height g) v)
      (v i) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((.number (j.val+1) : Code (Owners m) Index).run (height g) v)
      (j.val+1) 1 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact ((Large.Tests.le h₁ h₂).and (Large.Tests.le h₂ h₁)).iff le_antisymm_iff.symm

theorem who_ok (g : Gauge K) (he : Exact u₁ owner) (hi : 1 ≤ owner i) :
    ∃ j, j ∈ u₁.held ∧ i ∈ u₁.area j ∧
      Holds (Flow.seek (names i) (Online.ordered Finset.univ)) (height g)
        owner owner (some j) (11*m) 0 := by
  obtain ⟨j,hj,hs⟩ := he.some i hi
  obtain ⟨_|r,hh,hw⟩ := seek_spec (names_ok g owner i) (Online.ordered Finset.univ)
  · exact (hh j ⟨by simp,he.at_site j hj i hs⟩).elim
  obtain ⟨hr,hq⟩ := he.hit (i:=i) (j:=r) hh.2
  exact ⟨r,hr,hq,hw.weaken (by simp [mul_comm]) le_rfl⟩

abbrev Overlap (m : ℕ) := Option (Fin m × Fin m)

def Meet (u : Roster m) (S : Area m) : Overlap m → Prop
  | none => ∀ j ∈ u.held, Disjoint S (u.area j)
  | some (j,i) => j ∈ u.held ∧ i ∈ S ∧ i ∈ u.area j

def findW (S : Area m) : Overlap m → ℕ
  | none => 5*S.card
  | some _ => 5*S.card + 11*m

def detect (S : Area m) : Flow (Owners m) (Owners m) (Overlap m) :=
  (Flow.seek busy (Online.ordered S)).bind fun i =>
    match i with
    | none => ret none
    | some r => (Flow.seek (names r) (Online.ordered Finset.univ)).bind fun j => ret (j.map (fun s => (s,r)))

theorem detect_ok (g : Gauge K) (he : Exact u₁ owner) (S : Area m) :
    ∃ f, Meet u₁ S f ∧ Holds (detect S) (height g) owner owner f (findW S f) 0 := by
  obtain ⟨_|i,hh,hw⟩ := seek_spec (busy_ok g owner) (Online.ordered S)
  · refine ⟨none,?_,?_⟩
    · intro j hj
      apply disjoint_left.mpr
      intro r hr h
      exact hh r ⟨Online.mem_ordered.mpr hr,by rw [he.at_site _ hj _ h];omega⟩
    unfold detect
    exact (hw.bind (ret_spec (none : Overlap m) _ _)).weaken (w':=5*S.card) (by simp [mul_comm]) le_rfl
  obtain ⟨j,hj,hq,hk⟩ := who_ok g he (i:=i) hh.2
  refine ⟨some (j,i),⟨hj,Online.mem_ordered.mp hh.1,hq⟩,?_⟩
  unfold detect
  exact (hw.bind (hk.bind (f:=fun z => ret (z.map (fun s => (s,i))))
    (ret_spec (some (j,i)) _ _))).weaken (w':=5*S.card + 11*m) (by simp [mul_comm]) le_rfl

end Round
end Rank2.Local
