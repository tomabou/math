import NR15.DP.Tests

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

/-- The column has a specified coefficient on the exterior of a cut. -/
def Line (R D : Finset ℕ) (θ a : Col F) (t : F) : Prop :=
  ∀ i ∈ R, i ∉ D → a i = t * θ i

def Bound (R D : Finset ℕ) (A : Columns F) (θ f : Col F) : Prop :=
  ∀ j ∈ D, Line R D θ (A j) (f j)

theorem Line.form (h : Line R D θ a t) (sub : P ⊆ R) (x : Col F) :
    read (P \ D) x a = t * read (P \ D) x θ := by
  unfold read
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [h i (sub (mem_sdiff.mp hi).1) (mem_sdiff.mp hi).2,mul_left_comm]

theorem Line.split (h : Line R D θ a t) (sub : P ⊆ R) (x : Col F) :
    read P x a = t * read (P \ D) x θ + read (P ∩ D) x a := by
  rw [read_split P D,h.form sub]

def mix (D : Finset ℕ) (x y : Col F) (i : ℕ) := if i ∈ D then x i else y i

theorem mix_outer (P D : Finset ℕ) (x y a : Col F) :
    read (P \ D) (mix D x y) a = read (P \ D) y a :=
  read_congr (fun _ hi => ite_eq_right (mem_sdiff.mp hi).2) (fun _ _ => rfl)

theorem mix_inner (P D : Finset ℕ) (x y a : Col F) :
    read (P ∩ D) (mix D x y) a = read (P ∩ D) x a :=
  read_congr (fun _ hi => ite_eq_left (mem_inter.mp hi).2) (fun _ _ => rfl)

theorem mix_split (P D : Finset ℕ) (x y a : Col F) :
    read P (mix D x y) a = read (P \ D) y a + read (P ∩ D) x a := by
  rw [read_split P D,mix_outer,mix_inner]

theorem mix_zero (P D : Finset ℕ) (y a : Col F) :
    read P (mix D 0 y) a = read (P \ D) y a := by
  rw [mix_split,Vanish.left (x:=0) (fun _ _ => rfl),add_zero]

def Inside (A : Columns F) (f a : Col F) (t : F) (P : Finset ℕ) : Prop :=
  ∀ (x : Col F) (z : F), (∀ j ∈ P, f j * z + read P x (A j) = 0) →
    t * z + read P x a = 0 → z = 0 ∧ Vanish P x

theorem outside_card (dv : D ⊆ V) : (P \ D) \ V = P \ V := by
  ext i
  simp only [mem_sdiff]
  exact ⟨fun e => ⟨e.1.1,e.2⟩,fun e => ⟨⟨e.1,fun k => e.2 (dv k)⟩,e.2⟩⟩

theorem Pair.outer (h : Pair V A a b P) (pr : P ⊆ R) (dv : D ⊆ V)
    (k : Bound R D A θ f) (u : Line R D θ a t) :
    Pair V A θ b (P \ D) := by
  refine ⟨by rw [outside_card dv,h.two],?_⟩
  intro x hv hθ hb
  have y : Vanish P (mix D 0 x) := by
    apply h.inject
    · intro j hj
      rw [mix_zero]
      by_cases z : j ∈ D
      · rw [(k _ z).form pr,hθ,mul_zero]
      exact hv _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hj).1,z⟩,(mem_inter.mp hj).2⟩)
    · rw [mix_zero,u.form pr,hθ,mul_zero]
    · rwa [mix_zero]
  intro i hi
  simpa only [mix,ite_eq_right (mem_sdiff.mp hi).2] using y i (mem_sdiff.mp hi).1

theorem Pair.inside (h : Pair V A a b P) (pr : P ⊆ R) (dv : D ⊆ V)
    (k : Bound R D A θ f) (u : Line R D θ a t) :
    Inside A f a t (P ∩ D) := by
  intro x w hv ha
  obtain ⟨y,hy,hθ,hb⟩ := (h.outer pr dv k u).interpolate
    (fun j => -read (P ∩ D) x (A j)) w (-read (P ∩ D) x b)
  have z : Vanish P (mix D x y) := by
    apply h.inject
    · intro j hj
      rw [mix_split]
      by_cases v : j ∈ D
      · rw [(k _ v).form pr,hθ]
        exact hv j (mem_inter.mpr ⟨(mem_inter.mp hj).1,v⟩)
      · rw [hy j (mem_inter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hj).1,v⟩,
          (mem_inter.mp hj).2⟩),neg_add_cancel]
    · rwa [mix_split,u.form pr,hθ]
    · rw [mix_split,hb,neg_add_cancel]
  constructor
  · rw [← hθ,← mix_outer _ _ x]
    exact Vanish.left (fun i hi => z i (mem_sdiff.mp hi).1) _
  intro i hi
  simpa only [mix,ite_eq_left (mem_inter.mp hi).2] using z i (mem_inter.mp hi).1

theorem pair_split (pr : P ⊆ R) (dv : D ⊆ V) (k : Bound R D A θ f)
    (u : Line R D θ a t) :
    Pair V A a b P ↔ Pair V A θ b (P \ D) ∧ Inside A f a t (P ∩ D) := by
  refine ⟨fun h => ⟨h.outer pr dv k u,h.inside pr dv k u⟩,?_⟩
  rintro ⟨q,h⟩
  refine ⟨by rw [← outside_card dv,q.two],?_⟩
  intro x hv ha hb
  have z := h x (read (P \ D) x θ) (by
    intro j hj
    rw [← (k j (mem_inter.mp hj).2).split pr]
    exact hv _ (mem_inter.mpr ⟨(mem_inter.mp hj).1,dv (mem_inter.mp hj).2⟩))
    ((u.split pr x).symm.trans ha)
  have eq (c : Col F) : read P x c = read (P \ D) x c := by
    rw [read_split P D,z.2.left,add_zero]
  have w := q.inject x (by
    intro j hj
    rw [← eq]
    exact hv _ (mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hj).1).1,(mem_inter.mp hj).2⟩))
    z.1 ((eq b).symm.trans hb)
  intro i hi
  by_cases t : i ∈ D
  · exact z.2 _ (mem_inter.mpr ⟨hi,t⟩)
  · exact w _ (mem_sdiff.mpr ⟨hi,t⟩)

end NR15.DP
