import NR15.Root.Trial

/-! A sparse trial can be run by peeling, then reinserting,
successive boundary layers. There is no need to compute a guide
on a sparse graph. At a layer meeting a target for the first time,
the marked axes are precisely its exposed axes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open Matrix Finset
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq F]
  {K : Matrix I I F} {w : I → ℕ} {a : ℕ} {i j : I} {S T A : Finset I}
  {L : I → H}

def touch (K : Matrix I I F) (A : Finset I) (S : Finset I) :=
  ∃ i ∈ S, Exposed K A i

theorem touched_iff (h : Proper L K S) (m : S ⊆ A)
    (d : touch K A S) (u : i ∈ S) : Exposed K A i ↔ Exposed K S i := by
  constructor
  · rintro ⟨j,n,e⟩
    exact ⟨_,fun z => n (m z),e⟩
  intro v
  obtain ⟨x,y,j,k,g⟩ := d
  have r := same_hits h.2.2.2 y u ⟨j,fun z => k (m z),g⟩ v
  have p : j ∈ hits K x \ S := mem_sdiff.mpr ⟨mem_hits.mpr g,fun z => k (m z)⟩
  rw [r] at p
  exact ⟨j,k,mem_hits.mp (mem_sdiff.mp p).1⟩

def sparseTrial (K : Matrix I I F) (L : I → H) (A : Finset I) : Trial K L where
  target S := Proper L K S ∧ S ⊆ A ∧ touch K A S
  mark i := Exposed K A i
  allow i := i ∈ A
  proper h := h.1
  permits h m := h.2.1 m
  exposed h m := touched_iff h.1 h.2.1 h.2.2 m

theorem sparse_good {x : I} (u : x ∉ A) (v : K x i ≠ 0) :
    (sparseTrial K L A).Compare i j true (diff K i j (K x j / K x i)) := by
  apply diff_search
  intro S h b c
  have nx : x ∉ S := fun z => u (h.2.1 z)
  obtain ⟨q,_,e⟩ := factor h.1.2.2.2 b c ⟨x,nx,v⟩
  rw [(div_eq_iff v).mpr (e _ nx)]
  exact e

theorem sparse_bound {q : F} (a₁ : deg K w i ≤ 3*a) (a₂ : deg K w j ≤ 3*a) :
    mass w (diff K i j q) ≤ 6*a := by
  have s : diff K i j q ⊆ hits K i ∪ hits K j := by
    intro x m
    simp only [mem_diff] at m
    simp
    by_contra! e
    exact m (by simp [e.1,e.2])
  have b : mass w (hits K i ∪ hits K j) + mass w (hits K i ∩ hits K j) =
      deg K w i + deg K w j := sum_union_inter ..
  have l := mono (w:=w) s
  omega

open Classical in
def peel (K : Matrix I I F) (L : I → H) (A : Finset I) :=
  A.filter fun i => ∀ j, L j = L i → ¬Exposed K A j

@[simp] theorem mem_peel : i ∈ peel K L A ↔ i ∈ A ∧ ∀ j, L j = L i → ¬Exposed K A j := by
  classical
  simp [peel]

theorem peel_subset (K : Matrix I I F) (L : I → H) (A : Finset I) : peel K L A ⊆ A :=
  fun _ v => (mem_peel.mp v).1

theorem peel_strict (h : touch K A A) : peel K L A ⊂ A := by
  obtain ⟨x,e,g⟩ := h
  exact ⟨peel_subset ..,fun s => (mem_peel.mp (s e)).2 _ rfl g⟩

theorem peel_all (u : AllOrNone L A) : AllOrNone L (peel K L A) := by
  intro i m j e
  obtain ⟨x,y⟩ := mem_peel.mp m
  exact mem_peel.mpr ⟨u _ x _ e,fun _ g => y _ (g.trans e)⟩

theorem peel_shut (v : i ∈ peel K L A) : hits K i ⊆ A := by
  intro x u
  by_contra h
  exact (mem_peel.mp v).2 _ rfl ⟨_,h,mem_hits.mp u⟩

theorem succeeds_or_remains (h : Proper L K S) (s : S ⊆ A) :
    (sparseTrial K L A).target S ∨ S ⊆ peel K L A := by
  by_cases u : touch K A S
  · exact Or.inl ⟨h,s,u⟩
  exact Or.inr fun i m => mem_peel.mpr ⟨s m,fun j e d => u ⟨j,h.2.2.1 _ m _ e,d⟩⟩

theorem sparse_forces (h : (sparseTrial K L A).target S)
    (p : i ∈ peel K L A) (u : i ∈ S) : hits K i ⊆ S :=
  Trial.shut h u ((mem_peel.mp p).2 _ rfl)

theorem silent_cut (h : ¬touch K A A) (s : AllOrNone L A) (a : A.Nonempty)
    (b : A ≠ univ) : Proper L K A := by
  refine ⟨a,b,s,0,0,fun i m j n => ?_⟩
  simp
  by_contra e
  exact h ⟨i,m,j,mem_compl.mp n,e⟩

end NR15.Root.DNS
