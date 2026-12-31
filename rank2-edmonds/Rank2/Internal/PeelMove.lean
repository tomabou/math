import Rank2.Internal.PeelSwitch

/-! A scan interrupted only by the one newly forced column.
The order of a scan is columns first, rows second. Removing an
incidence can force at most one additional column. -/
set_option autoImplicit false
namespace Rank2.Peel
open Finset
variable {n : ℕ} {G : Graph n} {s : Lane n} {σ : Map n} {i j r : Fin n} {b : ℕ}

def Lane.Forced (s : Lane n) (G : Graph n) (i : Fin n) :=
  s.cols i = true ∧ s.count G i = 1

instance (s : Lane n) (G : Graph n) (i : Fin n) : Decidable (s.Forced G i) := by
  unfold Lane.Forced
  infer_instance

theorem Lane.connected_drop (s : Lane n) (G : Graph n) (i r j : Fin n) :
    (s.drop i r).connected G j = (s.connected G j).erase r := by
  ext a
  by_cases ha : a = r
  · simp [ha,drop]
  simp [drop,ha]

theorem Lane.force_after (h : (s.drop i r).Forced G j) (hne : j ≠ G.other i r)
    (hi : G.Inc i r) : j ≠ i ∧ s.Forced G j := by
  have hji : j ≠ i := by rintro rfl; simp [drop,Forced] at h
  have hmem : r ∉ s.connected G j := fun hr => hne (hi.other (mem.mp hr).2 hji)
  unfold Forced count at h
  rw [connected_drop,erase_eq_of_notMem hmem] at h
  exact ⟨hji,by simpa [Forced,count,drop,Function.update_of_ne hji] using h⟩

def Lane.size (s : Lane n) : ℕ := (univ.filter fun i => s.rows i = true).card

theorem Lane.size_drop (hr : s.rows r = true) (i : Fin n) :
    (s.drop i r).size + 1 = s.size := by
  have he : (univ.filter fun a => (s.drop i r).rows a = true) =
      (univ.filter fun a => s.rows a = true).erase r := by
    ext a
    rw [mem_filter,mem_erase,mem_filter]
    by_cases h : a = r <;> simp [drop,h]
  rw [size,he]
  exact card_erase_add_one (by simp [hr])

structure State (n : ℕ) where
  lane : Lane n
  time : ℕ
  busy : Bool
  pos : Fin n

namespace State
variable {x : State n}

structure Valid (G : Graph n) (x : State n) : Prop where
  possible : x.lane.Viable G
  scanned : ∀ j : Fin n, j.val < x.time → x.lane.Forced G j → x.busy = true ∧ j = x.pos
  forced : x.busy = true → x.lane.Forced G x.pos
  closed : ∀ a : Fin n, n+a.val < x.time → x.lane.rows a = false

def commit (G : Graph n) (x : State n) (i r : Fin n) (b : ℕ) : State n :=
  let t := x.lane.drop i r
  let j := G.other i r
  ⟨t,b,decide (t.Forced G j),j⟩

theorem commit_ok (h : x.lane.Extends G σ)
    (hc : ∀ j : Fin n, j.val < b → x.lane.Forced G j → j = i)
    (hr : ∀ a : Fin n, n+a.val < b → a ≠ σ i → x.lane.rows a = false) :
    Valid G (commit G x i (σ i) b) := by
  refine ⟨⟨σ,h.drop i⟩,?_,fun h => of_decide_eq_true h,?_⟩
  · intro j hj hf
    by_cases he : j = G.other i (σ i)
    · subst j
      exact ⟨decide_eq_true hf,rfl⟩
    obtain ⟨hne,hf'⟩ := Lane.force_after hf he (h.valid.2 i)
    exact False.elim (hne (hc _ hj hf'))
  intro a ha
  by_cases he : a = σ i
  · simp [commit,Lane.drop,he]
  exact (Function.update_of_ne he false _).trans (hr _ ha he)

end State
end Rank2.Peel
