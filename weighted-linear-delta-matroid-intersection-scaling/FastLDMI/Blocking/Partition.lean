import FastLDMI.Core.Pfaffian

/-!
Algebraic decomposition of a Pfaffian by any partition of its nonzero
matching terms. The proof is by row expansion. The partition need not be
enumerated by the algorithm, and no assumption of noncancellation is used.
-/

namespace FastLDMI.Blocking
open LDMI Finset Pf
noncomputable section
open scoped Classical

variable {V K J : Type} [Fintype V] [DecidableEq V] [Field K] {A B : Mat V K}
  {s : Finset V} {m : V → V} {x y : V}

theorem expand_pair (a : Alt A) (hx : x ∈ s) :
    pf A s =
      ∑ y ∈ s.erase x, A x y * sign K s x * sign K (s.erase x) y *
        pf A ((s.erase x).erase y) := by
  rw [expand a hx,row]
  refine Eq.trans (sum_subset (f := fun y => A x y * del x (del y (pf A)) s)
    (subset_univ (s.erase x)) ?_).symm ?_
  · intro y _ hy; simp [del,hx,hy]
  · exact sum_congr rfl fun i hi => by simp [del,hx,hi,mul_assoc]

theorem pf_congr (a : Alt A) (b : Alt B)
    (same : ∀ i ∈ s, ∀ j ∈ s, A i j = B i j) : pf A s = pf B s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := hs
      rw [expand_pair a hx,expand_pair b hx]
      refine sum_congr rfl fun y hy => ?_
      have sub := Finset.ssubset_of_subset_of_ssubset (erase_subset y (s.erase x)) (erase_ssubset hx)
      rw [same x hx y (mem_erase.mp hy).2,ih _ sub (fun i hi j hj =>
        same i (sub.1 hi) j (sub.1 hj))]
    · simp [not_nonempty_iff_eq_empty.mp hs,pf_empty]

structure Gates (J V : Type) where
  keep : J → V → V → Prop
  symm : ∀ j x y, keep j x y ↔ keep j y x

namespace Gates
variable (g : Gates J V) {js : Finset J}

def restrict (g : Gates J V) (A : Mat V K) (j : J) : Mat V K :=
  fun x y => if g.keep j x y then A x y else 0

omit [Fintype V] [DecidableEq V] in
theorem alt (a : Alt A) (j : J) : Alt (g.restrict A j) where
  diag x := by simp [restrict,a.diag]
  skew x y := by
    simp only [restrict,g.symm j x y,a.skew x y]
    split <;> simp

def admits (g : Gates J V) (j : J) (s : Finset V) (m : V → V) :=
  ∀ x ∈ s, g.keep j x (m x)

omit [Fintype V] in
theorem admits_link (j : J) (hx : x ∉ s) (hy : y ∉ s) :
    g.admits j (insert x (insert y s)) (link x y m) ↔ g.keep j x y ∧ g.admits j s m := by
  constructor
  · intro h
    refine ⟨by simpa using h x (by simp),?_⟩
    intro i hi
    simpa only [link_off hx hy hi] using h i (by simp [hi])
  · rintro ⟨h,k⟩ i hi
    simp only [mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · simpa using h
    · rw [link_r]; exact (g.symm _ _ _).mp h
    · rw [link_off hx hy hi]; exact k i hi

def Partitions (g : Gates J V) (A : Mat V K) (s : Finset V) (js : Finset J) : Prop :=
  ∀ m, Match (Edge A) s m → (js.filter fun j => g.admits j s m).card = 1

omit [Fintype V] in
theorem step (a : Alt A) (u : g.Partitions A s js)
    (hx : x ∈ s) (hy : y ∈ s.erase x) (e : Edge A x y) :
    g.Partitions A ((s.erase x).erase y) (js.filter fun j => g.keep j x y) := by
  intro m hm
  let t := (s.erase x).erase y
  have nx : x ∉ t := by simp [t]
  have ny : y ∉ t := by simp [t]
  have eq : insert x (insert y t) = s := by ext; unfold t; grind
  have match0 := hm.link nx ny (mem_erase.mp hy).1.symm e (a.flip e)
  have z := u _ (eq ▸ match0)
  rw [← eq] at z
  simp only [g.admits_link _ nx ny] at z
  rw [filter_filter]
  exact z

theorem partition (a : Alt A) (u : g.Partitions A s js) :
    pf A s = ∑ j ∈ js, pf (g.restrict A j) s := by
  induction s using Finset.strongInductionOn generalizing js with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨x,hx⟩ := hs
      rw [expand_pair a hx]
      simp_rw [expand_pair (g.alt a _) hx]
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      by_cases h : Edge A x y
      · have sub := Finset.ssubset_of_subset_of_ssubset
          (erase_subset y (s.erase x)) (erase_ssubset hx)
        rw [ih _ sub (g.step a u hx hy h), mul_sum, sum_filter]
        refine sum_congr rfl fun j _ => ?_
        by_cases e : g.keep j x y <;> simp [restrict,e]
      · have z : A x y = 0 := not_ne_iff.mp h
        simp [restrict,z]
    · rw [not_nonempty_iff_eq_empty.mp hs] at u ⊢
      have h := u id (Match.empty _ _)
      simp [admits] at h
      simp [pf_empty,h]

end Gates
end
end FastLDMI.Blocking
