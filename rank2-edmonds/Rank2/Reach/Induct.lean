import Rank2.Reach.Pieces

/-! Swapping one active coordinate at a time. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal

variable {P : Plan m} {l : Fin m} {z : Fin m → K}

theorem part_at (h : ∀ j, j ≠ i → x j = z j) :
    A * (scales z - scales x) * D = part A D (fun j => decide (j=i)) x z := by
  rw [← part_all]
  ext p q
  rw [part_apply,part_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases he : r.1 = i
  · simp [allY,he]
  · simp [h _ he]

theorem changed (hx : regular B (scales x)) (hz : regular B (scales z))
    (hp : Pattern P (outL A B x) D) (hi : P.active i = true)
    (h : ∀ j, j ≠ i → x j = z j) (q : T) :
    Parallel (P.base (outL A B x) i) ((outL A B z - outL A B x).col q) := by
  rw [outL_change hx hz,part_at h]
  apply part_line
  intro j hj
  have : j = i := of_decide_eq_true hj
  subst j
  exact hp.same _ _ hi hi rfl


theorem other_line (hx : regular B (scales x)) (hz : regular B (scales z))
    (hp : Pattern P (outL A B x) D) (hi : P.active i = true) (hl : l ≠ P.label i)
    (h : ∀ j, j ≠ i → x j = z j)
    (hh : part (outL A B z) D (P.slice l) z y = 0) :
    part (outL A B x) D (P.slice l) x y = 0 := by
  by_cases hj : ∃ j, P.slice l j = true
  · obtain ⟨j,hm⟩ := hj
    obtain ⟨ha,he⟩ := Plan.mem.mp hm
    have e : part (outL A B z) D (P.slice l) x y = 0 := by
      rw [part_congr (z:=z) (by
        intro k hk
        apply h
        rintro rfl
        exact hl (Plan.mem.mp hk).2.symm),hh]
    have e' : part (outL A B z - outL A B x) D (P.slice l) x y =
        -part (outL A B x) D (P.slice l) x y := by
      unfold part at *
      rw [Matrix.sub_mul,Matrix.sub_mul,Matrix.sub_mul,e,zero_sub]
    apply neg_eq_zero.mp
    rw [← e']
    ext p q
    have a := part_line (A:=outL A B z - outL A B x) (s:=P.slice l)
      (fun _ _ _ => changed hx hz hp hi h _) D x y q
    have b : Parallel (P.base (outL A B x) j)
        ((part (outL A B z - outL A B x) D (P.slice l) x y).col q) := by
      rw [e']
      have hc : Parallel (P.base (outL A B x) j)
          ((part (outL A B x) D (P.slice l) x y).col q) := by
        apply part_line
        intro k hk
        obtain ⟨ha',he'⟩ := Plan.mem.mp hk
        exact hp.same _ _ ha ha' (he.trans he'.symm)
      have hu := hc.smul (-1 : K)
      rw [neg_one_smul] at hu
      exact hu
    exact congrFun (b.forced a (hp.diff _ _ ha hi (he ▸ hl))) p
  · exact part_zero (fun j hj' => (hj ⟨j,hj'⟩).elim)

theorem one_swap (hs : Silent A B D) (hx : regular B (scales x))
    (hz : regular B (scales z)) (hy : regular B (scales y))
    (hp : Pattern P (outL A B x) (inR B D y)) (hi : P.active i = true)
    (h : ∀ j, j ≠ i → x j = z j)
    (hh : ∀ l, mixed A B D (P.slice l) z y = 0) :
    ∀ l, mixed A B D (P.slice l) x y = 0 := by
  have he : ∀ l, l ≠ P.label i → part (outL A B x) (inR B D y) (P.slice l) x y = 0 :=
    fun l hl => other_line hx hz hp hi hl h (hh l)
  intro l
  by_cases hl : l = P.label i
  · have hu := (part_sum hp x y).trans (hs.two hx hy)
    rw [Finset.sum_eq_single (P.label i) (fun l _ => he l) (by simp)] at hu
    subst l; exact hu
  · exact he l hl

theorem combination (h : Pattern P (genL A B) (genR B D)) (s t : Support m) :
    Pattern P (outL (A.map (high m K)) (B.map (high m K)) (target K s))
      (inR (B.map (high m K)) (D.map (high m K)) (target K t)) := by
  rw [← lift_outL,← lift_inR]
  refine ⟨?_,(h.map (lift K s)).alive,(h.map (lift K s)).same,(h.map (lift K s)).diff⟩
  intro i hi
  rcases h.inactive i hi with hh|hh
  · left; intro u; funext p
    change lift K s ((genL A B).col (i,u) p) = 0
    rw [hh]; exact map_zero _
  · right; intro u q
    change lift K t (genR B D (i,u) q) = 0
    rw [hh,map_zero]


theorem vanishing (h : Silent A B D) (hp : Pattern P (genL A B) (genR B D))
    (S : Finset (Fin m)) (s : Support m) (hs : ∀ i, P.active i = true → i ∉ S → s i = true) :
    ∀ l, mixed (A.map (high m K)) (B.map (high m K)) (D.map (high m K))
      (P.slice l) (target K s) (target K (allY m)) = 0 := by
  induction S using Finset.induction_on generalizing s with
  | empty =>
    intro l
    apply part_zero
    intro i hi
    simp [target,allY,hs i (Plan.mem.mp hi).1 (by simp)]
  | @insert i S hS ih =>
    by_cases he : P.active i = true
    · let u := Function.update s i true
      refine one_swap (h.map _) (target_regular B s) (target_regular B u)
        (target_regular B (allY m)) (combination hp s _) he ?_ (ih u ?_)
      · intro j hj
        simp [target,u,hj]
      · intro j hj hj'
        by_cases e : j = i
        · simp [u,e]
        · simp [u,e,hs j hj (by simp [hj',e])]
    · apply ih s
      intro j hj hj'
      exact hs j hj (by
        rw [Finset.mem_insert]
        rintro (rfl|hh)
        · exact he hj
        · exact hj' hh)

theorem classes (h : Silent A B D) (hp : Pattern P (genL A B) (genR B D)) (l : Fin m) :
    Two A B D (P.slice l) :=
  of_generic (vanishing h hp Finset.univ (allX m) (by simp) l)

theorem unions (h : Silent A B D) (hp : Pattern P (genL A B) (genR B D))
    (f : Fin m → Bool) (hs : ∀ i, P.active i = true → s i = f (P.label i)) :
    Two A B D s := by
  apply of_generic
  change part _ _ _ _ _ = _
  rw [part_inactive (combination hp _ _) _ _ _ f hs]
  apply Finset.sum_eq_zero
  intro l _
  split
  · exact vanishing h hp Finset.univ _ (by simp) _
  · rfl

end Rank2.Reach
