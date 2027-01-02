import NR15.DP.Merge

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

theorem pair_insert (ni : i ∉ P) (hi : i ∈ V) (v : a i ≠ 0) (z : b i = 0)
    (ha : ∀ j ∈ insert i P ∩ V, A j i = 0) :
    Pair V A a b (insert i P) ↔ Pair V A (A i) b P := by
  have sd : insert i P \ V = P \ V := by
    ext j
    simp only [mem_sdiff,mem_insert]
    exact ⟨fun h => ⟨h.1.resolve_left (fun e => h.2 (e ▸ hi)),h.2⟩,
      fun h => ⟨Or.inr h.1,h.2⟩⟩
  constructor
  · intro h
    refine ⟨by rw [← sd,h.two],?_⟩
    intro x hv hu hb
    let s := -read P x a / a i
    have w := h.inject (Function.update x i s)
      (by
        intro j hj
        rw [read_update ni,ha _ hj,mul_zero,zero_add]
        rcases mem_insert.mp (mem_inter.mp hj).1 with rfl|g
        · exact hu
        exact hv _ (mem_inter.mpr ⟨g,(mem_inter.mp hj).2⟩))
      (by rw [read_update ni,show s * a i = _ from div_mul_cancel₀ _ v,neg_add_cancel])
      (by rw [read_update ni,z,mul_zero,zero_add,hb])
    intro j hj
    have e := w _ (mem_insert_of_mem hj)
    rwa [Function.update_of_ne (show j ≠ i from fun g => ni (g ▸ hj))] at e
  intro h
  refine ⟨by rw [sd,h.two],?_⟩
  intro x hv hu hb
  have e (j) (hj : j ∈ insert i P ∩ V) : read P x (A j) = 0 := by
    have w := hv j hj
    rwa [read_insert ni,ha j hj,mul_zero,zero_add] at w
  rw [read_insert ni,z,mul_zero,zero_add] at hb
  have hx := h.inject x (by
    intro j hj
    exact e j (mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hj).1,(mem_inter.mp hj).2⟩))
    (e _ (mem_inter.mpr ⟨mem_insert_self _ _,hi⟩)) hb
  rw [read_insert ni,hx.left,add_zero] at hu
  intro j hj
  rcases mem_insert.mp hj with rfl|g
  · exact (mul_eq_zero.mp hu).resolve_right v
  exact hx j g

def Ends (R : Finset ℕ) (a b : Col F) (i : ℕ) : Prop :=
  ∀ j ∈ R, i < j → a j = 0 ∧ b j = 0

theorem Ends.lower (e : Ends R a b i) (g : Triangle R V A)
    (hi : i ∈ V) (z : b i = 0) : ∀ j ∈ R, i ≤ j → A i j = 0 ∧ b j = 0 := by
  intro j hj l
  exact ⟨g _ hi j hj l,l.eq_or_lt.elim (fun h => h ▸ z) (fun h => (e _ hj h).2)⟩

theorem Ends.pivot (e : Ends R a b i) (g : Triangle R V A) (hi : i ∈ V) (hr : i ∈ R)
    (v : a i ≠ 0) (z : b i = 0) (h : Pair V A a b P) (pr : P ⊆ R) (hp : i ∈ P) :
    Pair V A (A i) b (P.erase i) := by
  have l := (h.below g pr (i:=i+1) e).erase
  refine (pair_insert l.notMem hi v z ?_).mp (by rwa [insert_erase hp])
  intro j hj
  obtain ⟨p,q⟩ := mem_inter.mp hj
  apply g _ q _ hr
  rcases mem_insert.mp p with rfl|r
  · exact le_rfl
  exact (l _ r).le

theorem Ends.best (e : Ends R a b i) (g : Triangle R V A) (hi : i ∈ V) (hr : i ∈ R)
    (v : a i ≠ 0) (z : b i = 0) (h : Best R (Pair V A (A i) b) P) :
    Best R (Pair V A a b) (insert i P) := by
  have l := h.ok.below g h.sub (e.lower g hi z)
  refine ⟨insert_subset hr h.sub,(pair_insert l.notMem hi v z ?_).mpr h.ok,?_⟩
  · intro j hj
    obtain ⟨p,q⟩ := mem_inter.mp hj
    apply g _ q _ hr
    rcases mem_insert.mp p with rfl|r
    · exact le_rfl
    exact (l _ r).le
  intro Q sub ok
  by_cases t : i ∈ Q
  · exact (h.top _ ((erase_subset ..).trans sub) (e.pivot g hi hr v z ok sub t)).insert l.notMem
  have low := ok.below g sub (i:=i+1) e
  exact Covers.first (mem_insert_self ..) t
    (fun j hj => lt_of_le_of_ne (Nat.le_of_lt_succ (low _ hj)) (fun b => t (b ▸ hj)))

theorem Best.swap (h : Best R (Pair V A a b) P) : Best R (Pair V A b a) P :=
  h.transfer fun _ _ => ⟨Pair.swap,Pair.swap⟩

theorem Best.unsub (h : Best R (Pair V A a (b - t • a)) P) : Best R (Pair V A a b) P :=
  h.transfer fun _ _ => pair_sub _

end NR15.DP
