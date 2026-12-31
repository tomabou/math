import Rank2.Online.Address
import Rank2.Jet.Search
import Rank2.Large.Test

/-! Adjoin a queried site before evaluating a jet. The original list
is duplicate free. Each of its entries is copied unless it equals the
queried site. The latter is retained once at the end. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Sweep
open Matrix Transfer Pencil Reach Run Polynomial Code Finset History Large Large.Flow
open Internal (Cost Mid)
variable {m k h : ℕ} {K : Type} [Field K] [DecidableEq K]
  {x y : Fin m → K} {B : Mid m K} {i j : Fin m} {g : Gauge K} {l : Log m K}
  {S U : Area m} {θ φ : Line m → Bool} {W : Wire} {N p q : ℕ}


abbrev AreaAt (i : Fin m) := {S : Area m // i ∈ S}

def singletonAt (i : Fin m) : AreaAt i := ⟨{i},mem_singleton_self i⟩

def extendAt (j : Fin m) (s : AreaAt i) : AreaAt i :=
  ⟨insert j s.val,mem_insert_of_mem s.property⟩

def addSite (i : Fin m) : List (Fin m) → Flow W W (AreaAt i)
  | [] => ret (singletonAt i)
  | j::L =>
    let a := addSite i L
    test (Tests.both (.le (.number i.val) (.number j.val)) (.le (.number j.val) (.number i.val)))
      a (a.map (extendAt j))

def around (i : Fin m) (S : Area m) : AreaAt i := ⟨insert i S,mem_insert_self ..⟩

theorem addSite_ok (g : Gauge K) (x : W K) (i : Fin m) (L : List (Fin m)) :
    Holds (addSite i L) (height g) x x (around i L.toFinset) (9*L.length) 0 := by
  induction L with
  | nil =>
    rw [addSite,List.toFinset_nil]
    exact ret_spec ..
  | cons j L ih =>
    have ht := ((Tests.num i.val j.val (height g) x).and
      (Tests.num j.val i.val (height g) x)).iff (show _ ↔ i = j by rw [←le_antisymm_iff,Fin.ext_iff])
    rw [addSite,List.length_cons,List.toFinset_cons]
    by_cases he : i = j
    · have hr : around i (insert j L.toFinset) = around i L.toFinset := by
        apply Subtype.ext;simp [around,he]
      rw [hr]
      exact (test_yes (ht.yes he) ih).weaken (by omega) le_rfl
    have hr : around i (insert j L.toFinset) = extendAt j (around i L.toFinset) := by
      apply Subtype.ext;simp only [around,extendAt,insert_comm i j]
    rw [hr]
    exact (test_no (ht.no he) (ih.map (extendAt j))).weaken (by omega) le_rfl

theorem around_ok (g : Gauge K) (x : W K) (i : Fin m) (S : Area m) :
    Holds (addSite i (Online.ordered S)) (height g) x x (around i S) (9*S.card) 0 := by
  simpa using addSite_ok g x i (Online.ordered S)

end Rank2.Local.Sweep
