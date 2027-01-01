import FastLDMI.Blocking.Observe

/-!
Each live child slot is tested by one linear functional, even when
the parent itself carries a linear test. This is the substitution
argument needed to use the retained honest outputs.
-/

namespace FastLDMI.Blocking
open LDMI Pf Finset
noncomputable section

variable {U V K : Type} [Field K] [DecidableEq U] [Fintype U] [Fintype V]
    {A : Mat U K} {B : Mat V K} {S : Finset U} {r : U}
    {rows : U → V → K} {z : Option (V → K)}

theorem row_test (a : Alt A) (m : r ∈ S) (q : U → V → K) :
    ∃ y : V → K, ∀ v, Reg (setRow A r (fun j => test (q j) v)) S ↔ test y v ≠ 0 := by
  let T := S.erase r
  let w := mix q T (cof A T)
  refine ⟨w,fun v => ?_⟩
  have e := setRow_pf a (notMem_erase r S) (fun j => test (q j) v)
  rw [insert_erase m] at e
  have t (u v : V → K) : test u v = test v u := sum_congr rfl (fun _ _ => mul_comm ..)
  have k : test w v = ∑ j ∈ T, test (q j) v * cof A T j := by
    rw [t,test_mix]
    exact sum_congr rfl fun j _ => by rw [t v (q j),mul_comm]
  rw [regular_iff (setRow_alt a _ _),e,k]
  simp [T,sign_ne_zero]

omit [DecidableEq U] [Fintype U] in
theorem test_contact (B : Mat V K) (u v : V → K) :
    test (mv B u) v = contact B v u := sum_congr rfl (fun _ _ => mul_comm ..)

def Dressed (B : Mat V K) (rows : U → V → K) (S : Finset U) (z : Option (V → K)) :=
  Observes (pull B rows) rows S z

def question (B : Mat V K) (rows : U → V → K) (z : V → K) : Option U → V → K
  | none => -z
  | some j => mv B (rows j)

omit [Fintype U] in
theorem question_update (a : Alt B) (rows : U → V → K) (r : U) (z v : V → K) :
    let l := Function.update rows r v
    frame (pull B l) (fun i => test z (l i)) =
      setRow (frame (pull B rows) (fun i => test z (rows i))) (some r)
        (fun i => test (question B rows z i) v) := by
  dsimp only
  rw [pull_update a]
  funext x y
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some j =>
      by_cases e : j = r
      · subst j
        simp [frame,setRow,question,test,neg_mul,sum_neg_distrib]
      simp [frame,setRow,e]
  | some i =>
    cases y with
    | none =>
      by_cases e : i = r
      · subst i
        simp [frame,setRow,question,test,neg_mul,sum_neg_distrib]
      simp [frame,setRow,e]
    | some j => simp [frame,setRow,question,test_contact]

theorem slot_test (a : Alt B) (rows : U → V → K) (m : r ∈ S) (z : Option (V → K)) :
    ∃ q, ∀ v, Dressed B (Function.update rows r v) S z ↔ test q v ≠ 0 := by
  cases z with
  | none =>
    obtain ⟨q,p⟩ := row_test (pull_alt a rows) m (fun j => mv B (rows j))
    refine ⟨q,fun v => ?_⟩
    simp only [Dressed,Observes,pull_update a,← p,test_contact]
  | some z =>
    obtain ⟨q,p⟩ := row_test (frame_alt (pull_alt a rows) (fun i => test z (rows i)))
      ((star_some _ _).mpr m) (question B rows z)
    refine ⟨q,fun v => ?_⟩
    simp only [Dressed,Observes,question_update a,← p]

theorem Dressed.request (h : Dressed B rows S z) (a : Alt B) (m : r ∈ S) :
    ∃ q, test q (rows r) ≠ 0 ∧
      ∀ v, test q v ≠ 0 → Dressed B (Function.update rows r v) S z := by
  obtain ⟨q,p⟩ := slot_test a rows m z
  refine ⟨q,(p _).mp ?_,fun v => (p v).mpr⟩
  simpa using h

theorem Dressed.congr (h : Dressed B rows S z) (a : Alt B) {other : U → V → K}
    (eq : ∀ i ∈ S, rows i = other i) : Dressed B other S z := by
  refine (observes_congr (pull_alt a rows) (pull_alt a other) ?_ eq).mp h
  intro i hi j hj
  rw [pull,pull,eq i hi,eq j hj]

theorem Dressed.change (h : Dressed B rows S z) (a : Alt B) {r : U} {v : V → K}
    (q : Ray (rows r) v) : Dressed B (Function.update rows r v) S z := by
  by_cases m : r ∈ S
  · obtain ⟨u,d,p⟩ := h.request a m
    exact p _ ((q.test_iff _).mp d)
  apply h.congr a
  intro i hi
  have ne : i ≠ r := fun e => m (e ▸ hi)
  simp [ne]

theorem Dressed.rays (h : Dressed B rows S z) (a : Alt B) {other : U → V → K}
    (eq : ∀ i ∈ S, Ray (rows i) (other i)) : Dressed B other S z := by
  have tr (T : Finset U) (sub : T ⊆ S) :
      Dressed B (fun i => if i ∈ T then other i else rows i) S z := by
    induction T using Finset.induction_on with
    | empty => simpa using h
    | @insert i T hi ih =>
      have e := (ih (by grind)).change a (r := i) (v := other i) (by
        rw [if_neg hi]; exact eq _ (sub (mem_insert_self ..)))
      apply e.congr a
      intro j _
      by_cases ne : j = i
      · subst j; simp
      simp [ne]
  exact (tr _ Subset.rfl).congr a (by intro i hi; simp [hi])

theorem dressed_rays (a : Alt B) {other : U → V → K}
    (eq : ∀ i ∈ S, Ray (rows i) (other i)) :
    Dressed B rows S z ↔ Dressed B other S z :=
  ⟨fun h => h.rays a eq,fun h => h.rays a fun i hi => (eq i hi).symm⟩

end
end FastLDMI.Blocking
