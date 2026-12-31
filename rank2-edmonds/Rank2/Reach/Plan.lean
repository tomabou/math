import Rank2.Reach.Origin

/-! Plan of the line classes at the generic tuple, independent of the
embedding of this tuple into the two-tuple field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) J K} {x y : Fin m → K} {s : Support m} {i j : Fin m}
local notation "T" => Line m
open Internal

structure Plan (m : ℕ) where
  active : Support m
  label : Fin m → Fin m
  pick : Fin m → Fin 2

variable {P : Plan m}

def Plan.slice (P : Plan m) (l : Fin m) : Support m :=
  fun i => P.active i && decide (P.label i = l)

theorem Plan.mem {l : Fin m} :
    P.slice l i = true ↔ P.active i = true ∧ P.label i = l := by
  simp [slice]

def Plan.base (P : Plan m) (A : Matrix I T K) (i : Fin m) := A.col (i, P.pick i)

structure Pattern (P : Plan m) (A : Matrix I T K) (D : Matrix T J K) : Prop where
  inactive : ∀ i, P.active i = false →
    (∀ u, A.col (i,u) = 0) ∨ (∀ u q, D (i,u) q = 0)
  alive : ∀ i, P.active i = true → P.base A i ≠ 0
  same : ∀ i j, P.active i = true → P.active j = true → P.label i = P.label j →
    ∀ u, Parallel (P.base A i) (A.col (j,u))
  diff : ∀ i j, P.active i = true → P.active j = true → P.label i ≠ P.label j →
    ¬ Parallel (P.base A i) (P.base A j)

theorem Pattern.inactive_right (h : Pattern P A D) (ha : Live A) (hi : P.active i = false) :
    ∀ u q, D (i,u) q = 0 := by
  rcases h.inactive i hi with hh|hh
  · obtain ⟨u,hu⟩ := live_witness ha i
    exact (hu (hh u)).elim
  · exact hh


theorem Pattern.map (h : Pattern P A D) (f : K →+* F) : Pattern P (A.map f) (D.map f) where
  inactive i hi := by
    rcases h.inactive i hi with hh|hh
    · left; intro u; funext p
      change f (A.col (i,u) p) = 0
      rw [hh]; exact map_zero f
    · right; intro u q; simp [hh]
  alive i hi := by
    intro hz
    apply h.alive i hi
    funext p
    apply f.injective
    rw [Pi.zero_apply,map_zero]
    exact congrFun hz p
  same i j hi hj e u := (Parallel.map f).mpr (h.same i j hi hj e u)
  diff i j hi hj e h' := h.diff i j hi hj e ((Parallel.map f).mp h')

theorem two_cols (h : ∀ p q, A p (i,0)*D (i,0) q + A p (i,1)*D (i,1) q = 0)
    (hh : ∃ u q, D (i,u) q ≠ 0) (u v : Fin 2) :
    Parallel (A.col (i,u)) (A.col (i,v)) := by
  obtain ⟨l,q,hl⟩ := hh
  have H : Parallel (A.col (i,0)) (A.col (i,1)) := by
    refine Parallel.relation (D (i,0) q) (D (i,1) q) (fun p => h p q) ?_
    fin_cases l
    · exact Or.inl hl
    · exact Or.inr hl
  fin_cases u <;> fin_cases v
  · exact Parallel.refl _
  · exact H
  · exact H.symm
  · exact Parallel.refl _

theorem code_class {U V : Type} (f : U → V) :
    ∃ l : U → U, ∀ i j, l i = l j ↔ f i = f j := by
  let e : U → Set.range f := fun i => ⟨f i, i,rfl⟩
  let g : Set.range f → U := fun i => i.2.choose
  refine ⟨g ∘ e, fun i j => ⟨fun h => ?_, fun h => congrArg g (Subtype.ext h : e i = e j)⟩⟩
  have a : f (g (e i)) = f i := (e i).2.choose_spec
  have b : f (g (e j)) = f j := (e j).2.choose_spec
  exact a.symm.trans ((congrArg f h).trans b)


theorem pattern_of_site (h : ∀ i p q, A p (i,0)*D (i,0) q + A p (i,1)*D (i,1) q = 0) :
    ∃ P, Pattern P A D := by
  classical
  let r (i : Fin m) := ∃ u q, D (i,u) q ≠ 0
  let a (i : Fin m) := ∃ u, A.col (i,u) ≠ 0
  let pick (i : Fin m) := if ha : a i then ha.choose else (0 : Fin 2)
  let base (i : Fin m) := A.col (i,pick i)
  let act (i : Fin m) := decide (a i ∧ r i)
  have act_e (i) : act i = true ↔ a i ∧ r i := by simp [act]
  have alive (i) (hi : act i = true) : base i ≠ 0 := by
    have ha := ((act_e i).mp hi).1
    simp only [base,pick,dif_pos ha]; exact ha.choose_spec
  let cls (i : Fin m) := {j | Parallel (base i) (base j)}
  obtain ⟨l,hl⟩ := code_class cls
  have eq (i j) (hi : act i = true) (hj : act j = true) :
      l i = l j ↔ Parallel (base i) (base j) := by
    rw [hl]
    constructor
    · intro e
      change j ∈ cls i
      rw [e]
      exact Parallel.refl _
    · intro hp
      exact Set.ext fun k => ⟨fun hk => hp.symm.trans hk (alive i hi),
        fun hk => hp.trans hk (alive j hj)⟩
  refine ⟨⟨act,l,pick⟩,?_,alive,?_,?_⟩
  · intro i hi
    by_cases ha : a i
    · right
      intro u q
      by_contra hh
      exact Bool.noConfusion (hi.symm.trans ((act_e i).mpr ⟨ha,u,q,hh⟩))
    · exact Or.inl (not_exists_not.mp ha)
  · intro i j hi hj he u
    exact ((eq i j hi hj).mp he).trans (two_cols (h j) ((act_e j).mp hj).2 _ _) (alive j hj)
  · intro i j hi hj he
    exact mt (eq i j hi hj).mpr he

theorem Silent.pattern (h : Silent A B D) : ∃ P, Pattern P (genL A B) (genR B D) :=
  pattern_of_site ((h.map (liftHom m K)).site (good B))

theorem targets (h : Pattern P (genL A B) (genR B D)) (s : Support m) :
    Pattern P (outL (A.map (high m K)) (B.map (high m K)) (target K s))
      (inR (B.map (high m K)) (D.map (high m K)) (target K s)) := by
  rw [← lift_outL,← lift_inR]
  exact h.map _

end Rank2.Reach
