import NR53.BundleSortFill
import NR53.RankCostBudget
import NR53.BundleSortTape

/-! Separate the number of initial elements from the requested height of the online order tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {H n i j l k m : ℕ} {α : I → X}
  {S U : Finset ℕ} {A B : Finset (Fin n)} {x y : Fin n}
  {ρ : Fin n → ℕ} {σ : Fin n → Bool} {t : Book} {ds : List Edit}
  {r : Mem ℕ} {p : Mem Bool}

theorem fill_at (b : n+1 ≤ limit H) (h : Placed n m p r A σ ρ)
    (q : Shows H S (init H) σ ∅ ρ) (l : k ≤ n) :
    ∃ ds t U, byRank m (bucket r p n) k = entries ds ∧
      Run H S (init H) ds U t ∧
      Shows H U t σ (prefixOf A ρ k) ρ ∧
      t.1.2 = ds.length+1 ∧ ds.length ≤ k := by
  induction k with
  | zero =>
    rw [show prefixOf A ρ 0 = ∅ by simp [prefixOf]]
    exact ⟨[],_,_,empty_entries,Run.id ..,q,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨ds,t,W,b,z,d,c,u⟩ := ih (by omega)
    rw [show byRank m (bucket r p n) (k+1) =
      pushAxis m (bucket r p n k) (byRank m (bucket r p n) k) from rfl,b]
    rcases h.slot k with ⟨e,w⟩|⟨x,v,j,e,w⟩
    · rw [e,w]
      exact ⟨ds,t,W,rfl,z,d,c,Nat.le_succ_of_le u⟩
    have r' : t.1.2 < limit H := by omega
    obtain ⟨U,b₁,d₁⟩ := append_slot h v j d r'
    rw [e,w,pushAxis,ite_eq_right (Nat.succ_ne_zero _),Nat.add_sub_cancel,h.sides x,pushed]
    refine ⟨_,_,_,rfl,z.thenRun b₁,d₁,?_,?_⟩
    · change t.1.2+1 = _
      rw [List.length_append,List.length_singleton,c]
    simp only [List.length_append,List.length_singleton]
    omega

/-! The stored order, the maximum name and the remaining credit come from the same run of the initial script. -/
def fillCost (n H : ℕ) := (n+2)*perInsert H

structure Loaded (n H : ℕ) (A : Finset (Fin n)) (σ : Fin n → Bool) (ρ : Fin n → ℕ)
    (t : Book) (S : Finset ℕ) : Prop where
  showRank : Shows H S t σ A ρ
  used : t.1.2 ≤ n+1
  paid : prepay H S ≤ fillCost n H

theorem script_at (h : Placed n m p r A σ ρ) (b : n+1 ≤ limit H) :
    ∃ ds S, script n m p r = entries ds ∧
      Loaded n H A σ ρ (startEnd (H,ds)) S ∧
      startBill (H,ds) ≤ fillCost n H := by
  obtain ⟨U,t,f⟩ := empty H σ ρ
  obtain ⟨ds,q,W,a,z,d,c,l⟩ := fill_at b h t le_rfl
  have eq : prefixOf A ρ n = A := filter_true_of_mem (fun j u => (h.ranks j u).2)
  rw [eq] at d
  have r : startBill (H,ds) + prepay H W ≤ fillCost n H := by
    have g := z.time
    have u : 0 < perInsert H := by unfold perInsert;positivity
    have m := Nat.mul_le_mul_right (perInsert H) (show ds.length+2 ≤ n+2 by omega)
    rw [add_mul] at m
    change initFee H + spent H (init H) ds + 1 + prepay H W ≤ (n+2)*perInsert H
    omega
  refine ⟨ds,W,a,?_,(Nat.le_add_right ..).trans r⟩
  rw [startEnd,z.end_eq]
  exact ⟨d,by omega,(Nat.le_add_left ..).trans r⟩

/-! A trace of at most n edits initializes a height H order tree. Neither the running time nor the number of writes is proportional to the address space. -/
theorem fill_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (d : Code F (ℕ × Seed) Book) (C : ℕ),
      ∀ {n m H : ℕ} {p : Mem Bool} {r : Mem ℕ} {A : Finset (Fin n)}
        {σ : Fin n → Bool} {ρ : Fin n → ℕ}, Placed n m p r A σ ρ → n+1 ≤ limit H →
        let z := d.run (H,(n,m),p,r)
        (∃ S, Loaded n H A σ ρ z.1 S) ∧ z.2 ≤ C * fillCost n H := by
  obtain ⟨a,C,h⟩ := paid_toScript F
  obtain ⟨b,D,g⟩ := tape_program F
  refine ⟨(.seq (.pair .fst (.seq .snd (.seq a .snd))) b),C+D,?_⟩
  intro n m H p r A σ ρ e l
  obtain ⟨ds,S,q,k,u⟩ := script_at e l
  let i := ((n,m),p,r)
  have z : (a.run i).1.2 = (ds.length,atEdit ds) := by
    have y : (a.run i).1 = (n,script n m p r) := (h i).1
    rw [y,q]
    rfl
  have v : (a.run i).2 ≤ C*(n+1) := by
    exact_mod_cast (show ((a.run i).2:ℝ) ≤ C*((n+1:ℕ):ℝ) from (h i).2)
  have x : n+1 ≤ fillCost n H :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by unfold perInsert;positivity))
  have w : (b.run (H,ds.length,atEdit ds)).2 ≤ D*startBill (H,ds) := by
    exact_mod_cast (show ((b.run (H,ds.length,atEdit ds)).2:ℝ) ≤
      D*(startBill (H,ds):ℝ) from (g (H,ds)).2)
  dsimp only [Code.run]
  rw [z,add_mul]
  simp only [zero_add,add_zero]
  refine ⟨⟨S,?_⟩, Nat.add_le_add (v.trans (Nat.mul_le_mul_left _ x))
    (w.trans (Nat.mul_le_mul_left _ u))⟩
  rw [show (b.run (H,ds.length,atEdit ds)).1 = _ from (g (H,ds)).1]
  exact k

end NR53.OrderTree.Log
