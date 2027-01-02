import NR53.BundleSortTape
import NR53.RankCostBudget

/-! Place each active index in its own rank slot. Idle slots do not create edits. -/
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

structure Placed (n m : ℕ) (p : Mem Bool) (r : Mem ℕ) (A : Finset (Fin n))
    (σ : Fin n → Bool) (ρ : Fin n → ℕ) : Prop where
  reads : ∀ x : Fin n, p x.val = true ↔ x ∈ A
  ranks : ∀ x ∈ A, r x.val = ρ x ∧ ρ x < n
  inj : Function.Injective ρ
  sides : ∀ x : Fin n, decide (x.val < m) = σ x

def prefixOf (A : Finset (Fin n)) (ρ : Fin n → ℕ) (k : ℕ) := A.filter (fun x => ρ x < k)

theorem Placed.slot (h : Placed n m p r A σ ρ) (k : ℕ) :
    (bucket r p n k = 0 ∧ prefixOf A ρ (k+1) = prefixOf A ρ k) ∨
    ∃ i ∈ A, ρ i = k ∧ bucket r p n k = i.val+1 ∧
      prefixOf A ρ (k+1) = insert i (prefixOf A ρ k) := by
  rcases bucket_good r p n k with ⟨b,t⟩|⟨i,l,a,g,y⟩
  · refine .inl ⟨b,?_⟩
    ext x
    rw [prefixOf,prefixOf,mem_filter,mem_filter]
    apply and_congr_right
    intro q
    have e := t _ x.isLt ((h.reads x).mpr q)
    rw [(h.ranks x q).1] at e
    omega
  let j : Fin n := ⟨i,l⟩
  have u := (h.reads j).mp a
  have eq := (h.ranks j u).1.symm.trans g
  refine .inr ⟨j,u,eq,y,?_⟩
  ext x
  rw [prefixOf,prefixOf,mem_filter,mem_insert,mem_filter]
  by_cases h' : x = j
  · subst x
    simp [u,eq]
  have v : ρ x ≠ k := fun t => h' (h.inj (t.trans eq.symm))
  simp only [h',false_or]
  exact and_congr_right fun _ => by omega

/-! Append the exact edit for each occupied rank, at the current tail. The amortized insert cost carries the tree potential. -/
theorem append_slot (h : Placed n m p r A σ ρ) (e : x ∈ A) (y : ρ x = k)
    (d : Shows H S t σ (prefixOf A ρ k) ρ) (v : t.1.2 < limit H) :
    ∃ U, Run H S t [recordAdd σ x (false,0)] U (Grown H t x σ (false,0)) ∧
      Shows H U (Grown H t x σ (false,0)) σ (insert x (prefixOf A ρ k)) ρ := by
  have a : x ∉ prefixOf A ρ k := by simp [prefixOf,e,y]
  have g : Gap (prefixOf A ρ k) ρ x (false,0) :=
    .inl ⟨rfl,fun i u => by rw [y];exact (mem_filter.mp u).2⟩
  obtain ⟨U,s,l⟩ := d.add a g h.inj.injOn v
  refine ⟨U,⟨rfl,?_⟩,s⟩
  simpa only [List.length_singleton,one_mul,spent,play,add_zero,recordAdd,fee,
    ↓reduceIte] using l

end NR53.OrderTree.Log
