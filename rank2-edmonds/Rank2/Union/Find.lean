import Rank2.Online.Address
import Rank2.Union.Scan
import Rank2.Union.Basis

/-! Finding the same live representative for each occurrence of a
projective column label. All tests are scalar or individual index tests. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Keys
open Matrix Run Code Polynomial Internal Local
variable {n d w u v h b m l r : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {P Q : ℕ[X]} {z : Fin d → K}
open Large Large.Flow
variable {A B : Wire} {x : A K} {t : K → ℕ}

variable {p : Fin n → K} {f : Fin n → Fin n} {i j : Line m}
local notation "T" => Line m

def active (e : T ≃ Fin n) (p : Fin n → K) (f : Fin n → Fin n) (i : T) :=
  if p (e i) = 0 then none else
    (Online.ordered Finset.univ).find? (fun j : T => decide (p (e j) ≠ 0 ∧ f (e i) = f (e j)))

def plan (s : T → Option T) : Route m :=
  ⟨fun i => (s i).getD i,Finset.univ.filter (fun i => (s i).isSome)⟩

theorem active_some (e : T ≃ Fin n) (f : Fin n → Fin n) (hi : p (e i) ≠ 0) :
    ∃ j, active e p f i = some j ∧ p (e j) ≠ 0 ∧ f (e i) = f (e j) := by
  unfold active
  rw [ite_eq_right hi]
  cases hh : List.find? _ _ with
  | none =>
    have he := List.find?_eq_none.mp hh i (by simp)
    simp [hi] at he
  | some j =>
    have ht := List.find?_some hh
    exact ⟨j,rfl,of_decide_eq_true ht⟩

theorem active_live (e : T ≃ Fin n) (p : Fin n → K) (f : Fin n → Fin n) (i : T) :
    p (e i) ≠ 0 ↔ i ∈ (plan (active e p f)).live := by
  by_cases hi : p (e i) = 0
  · simp [plan,active,hi]
  · obtain ⟨j,hj,_⟩ := active_some e f hi
    simp [plan,hj,hi]

theorem active_picks (e : T ≃ Fin n) (p : Fin n → K) (f : Fin n → Fin n) :
    Picks (e.symm ∘ f ∘ e) (plan (active e p f)) where
  inSet i hi := by
    obtain ⟨j,hj,hp,_⟩ := active_some e f ((active_live ..).mpr hi)
    exact (active_live ..).mp (by simpa [plan,hj] using hp)
  label i hi := by
    obtain ⟨j,hj,_,hf⟩ := active_some e f ((active_live ..).mpr hi)
    simp [plan,hj,hf]
  same i hi j hj he := by
    have ei := (active_live ..).mpr hi
    have ej := (active_live ..).mpr hj
    have ef : f (e i) = f (e j) := e.symm.injective he
    obtain ⟨k,hk,_⟩ := active_some e f ei
    have hu : active e p f j = active e p f i := by simp [active,ef,ei,ej]
    simp [plan,hu,hk]

def num (a : Fin n) : Code (Node n) Index := .toNat (atIdx .snd a)
def matchesLabel (i j : Fin n) : Code (Node n) Flag :=
  Tests.both (Tests.neg (.isZero (atIdx .fst j)))
    (Tests.both (.le (num i) (num j)) (.le (num j) (num i)))

theorem num_ok (g : Gauge K) (p : Fin n → K) (f : Fin n → Fin n) (i : Fin n) :
    Meets ((num i).run (height g) (p,f)) (f i).val 3 0 := ⟨rfl,le_rfl,le_rfl⟩

theorem matches_ok (g : Gauge K) (p : Fin n → K) (f : Fin n → Fin n) (i j : Fin n) :
    Tests (matchesLabel i j) (height g) (p,f) (p j ≠ 0 ∧ f i = f j) 23 0 := by
  have hp : Meets ((atIdx .fst j : Code (Node n) _).run (height g) (p,f)) (p j) 2 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hh := (Tests.le (num_ok g p f i) (num_ok g p f j)).and
    (Tests.le (num_ok g p f j) (num_ok g p f i))
  exact (Tests.zero hp).not.and (hh.iff (le_antisymm_iff.symm.trans Fin.val_inj))

end Rank2.Keys
