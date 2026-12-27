import GeneralMatching.Forest.Cuts

/-! 補題 1 の最適性証明。双対価格の総和と完全解の費用を比較する。 -/
namespace GM
open Finset
noncomputable section
variable {A : Type} [AddCommMonoid A]

def charge (F : Tree) (g : Ends) (y : ℕ → A) (e : ℕ) :=
  ∑ i ∈ F.I, if Crosses g (F.D i) e then y i else 0

def Tight (F : Tree) (g : Ends) (c y : ℕ → A) (e : ℕ) := charge F g y e = c e

def UnitCuts (F : Tree) (g : Ends) (M : List ℕ) :=
  ∀ i ∈ F.I, (cut g (F.D i) M).card = 1

variable {F : Tree} {G : Network} {g : Ends} {M N : List ℕ}
  {c y w : ℕ → A} {e i j : ℕ}

theorem charge_add (F : Tree) (g : Ends) (y w : ℕ → A) (e : ℕ) :
    charge F g (fun i => y i + w i) e = charge F g y e + charge F g w e := by
  rw [charge,charge,charge,←sum_add_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem charge_sum (F : Tree) (g : Ends) (y : ℕ → A) (M : List ℕ) :
    ∑ e ∈ M.toFinset, charge F g y e = ∑ i ∈ F.I, (cut g (F.D i) M).card • y i := by
  unfold charge
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by rw [←sum_filter,sum_const]; rfl

theorem UnitCuts.value (unit : UnitCuts F g M) (tight : ∀ e ∈ M, Tight F g c y e) :
    ∑ e ∈ M.toFinset, c e = ∑ i ∈ F.I, y i := by
  refine Eq.trans (sum_congr rfl fun e he => (tight e (List.mem_toFinset.mp he)).symm) ?_
  rw [charge_sum]
  exact sum_congr rfl fun i hi => by rw [unit i hi,one_nsmul]

variable [LinearOrder A] [IsOrderedAddMonoid A]

structure Dual (F : Tree) (G : Network) (c y : ℕ → A) : Prop where
  vertices : F.leaves = G.V
  odd : F.OddTree
  sign : ∀ i ∈ F.branch, 0 ≤ y i
  feasible : ∀ e ∈ G.E, charge F G.toEnds y e ≤ c e

structure Realizes (F : Tree) (G : Network) (c y : ℕ → A) (M : List ℕ) : Prop where
  dual : Dual F G c y
  full : Spans G M
  tight : ∀ e ∈ M, Tight F G.toEnds c y e
  unit : UnitCuts F G.toEnds M

theorem Dual.weak (h : Dual F G c y) (p : Spans G M) :
    ∑ i ∈ F.I, y i ≤ ∑ e ∈ M.toFinset, c e := by
  apply le_trans _ (sum_le_sum (s:=M.toFinset) fun e he => h.feasible _ (p.uses e (List.mem_toFinset.mp he)))
  rw [charge_sum]
  apply sum_le_sum
  intro i hi
  by_cases hl : i ∈ F.leaves
  · rw [Tree.cross_leaf h.vertices p hl,one_nsmul]
  have hs := h.sign i (Tree.mem_branch.mpr ⟨hi,hl⟩)
  simpa only [one_nsmul] using nsmul_le_nsmul_left hs (h.odd.crossing h.vertices p hi)

theorem Realizes.best (h : Realizes F G c y M) (k : Spans G N) :
    ∑ e ∈ M.toFinset, c e ≤ ∑ e ∈ N.toFinset, c e :=
  (h.unit.value h.tight).trans_le (h.dual.weak k)

theorem Realizes.cheapest {y : ℕ → ℝ} (h : Realizes F G G.w y M) (k : Spans G N) :
    PriceOf G M ≤ PriceOf G N := h.best k

end
end GM
