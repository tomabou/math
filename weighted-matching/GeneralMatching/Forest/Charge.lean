import GeneralMatching.Forest.Dual
import GeneralMatching.Forest.Fold

/-! 根をまたぐ辺と、指定した閉路の辺の負担額を累積価格から計算する。 -/
namespace GM
open Finset
noncomputable section

def joinsBelow (F : Tree) (g : Ends) (a e b : ℕ) :=
  (g.a e ∈ F.D a ∧ g.b e ∈ F.D b) ∨ (g.b e ∈ F.D a ∧ g.a e ∈ F.D b)

def Between (F : Tree) (g : Ends) (i e : ℕ) :=
  ∃ a ∈ F.C i, ∃ b ∈ F.C i, a ≠ b ∧ joinsBelow F g a e b

def External (F : Tree) (g : Ends) (e : ℕ) := F.top (g.a e) ≠ F.top (g.b e)
def upper (F : Tree) (g : Ends) : Ends := g.rename F.top

variable {F : Tree} {G : Network} {g : Ends} {i j k a b v e : ℕ}
  {A : Type} [AddCommMonoid A]

namespace Tree

theorem height_eq (F : Tree) (y : ℕ → A) (v : ℕ) :
    F.height y v = ∑ i ∈ F.I, if v ∈ F.D i then y i else 0 := by
  rw [height,anc,sum_filter]

theorem no_common (h : External F g e) (hi : i ∈ F.I)
    (ha : g.a e ∈ F.D i) (hb : g.b e ∈ F.D i) : False :=
  h ((same hi ha).trans (same hi hb).symm)

theorem side (F : Tree) (g : Ends) (y : ℕ → A) (e : ℕ) :
    F.height y (g.a e) + F.height y (g.b e) =
      charge F g y e + ∑ i ∈ F.I, if g.a e ∈ F.D i ∧ g.b e ∈ F.D i then y i+y i else 0 := by
  rw [height_eq,height_eq,←sum_add_distrib,charge,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases a : g.a e ∈ F.D j <;> by_cases b : g.b e ∈ F.D j <;> simp [Crosses,a,b]

theorem outside (y : ℕ → A) (h : External F g e) :
    charge F g y e = F.height y (g.a e) + F.height y (g.b e) := by
  rw [F.side]
  rw [sum_eq_zero (s:=F.I) (fun i hi => if_neg (show ¬(g.a e ∈ F.D i ∧ g.b e ∈ F.D i) from
    fun he => no_common h hi he.1 he.2)),add_zero]

theorem separates (hi : i ∈ F.I) (ha : a ∈ F.C i) (hb : b ∈ F.C i) (ne : a ≠ b)
    {u v : ℕ} (hu : u ∈ F.D a) (hv : v ∈ F.D b) (hj : j ∈ F.I)
    (u' : u ∈ F.D j) (v' : v ∈ F.D j) : i ∈ F.D j := by
  by_contra hn
  have below {s w} (hs : s ∈ F.C i) (hw : w ∈ F.D s) (hm : w ∈ F.D j) : j ∈ F.D s := by
    rcases chain (F.kids _ hi hs) hj hw hm with he|he
    · by_cases e : j = s
      · subst j; exact F.self _ (F.kids _ hi hs)
      exact (hn (strict_parent hi hs hj he e)).elim
    · exact he
  exact ne ((F.split _ hi).uniq ha hb (below ha hu u') (below hb hv v'))

theorem deeper (hi : i ∈ F.I) (h : Between F g i e) :
    g.a e ∈ F.D i ∧ g.b e ∈ F.D i := by
  obtain ⟨a,ha,b,hb,_,p⟩ := h
  have hs := (child_sub hi ha).trans (erase_subset ..)
  have ht := (child_sub hi hb).trans (erase_subset ..)
  exact p.elim (fun t => ⟨hs t.1,ht t.2⟩) (fun t => ⟨ht t.2,hs t.1⟩)

theorem meeting (hi : i ∈ F.I) (h : Between F g i e) (hj : j ∈ F.I) :
    g.a e ∈ F.D j ∧ g.b e ∈ F.D j ↔ i ∈ F.D j := by
  have d := deeper hi h
  refine ⟨?_,fun he => ⟨descend hj he d.1,descend hj he d.2⟩⟩
  obtain ⟨a,ha,b,hb,ne,p⟩ := h
  exact fun t => p.elim (fun v => separates hi ha hb ne v.1 v.2 hj t.1 t.2)
    (fun v => separates hi ha hb ne v.1 v.2 hj t.2 t.1)

theorem internal_edge (y : ℕ → A) (hi : i ∈ F.I) (h : Between F g i e) :
    F.height y (g.a e) + F.height y (g.b e) =
      charge F g y e + (F.height y i + F.height y i) := by
  rw [F.side,height_eq,←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j hj
  simp only [meeting hi h hj]
  split <;> simp

theorem root_cross (hi : i ∈ F.R) (ha : g.a e ∈ F.I) (hb : g.b e ∈ F.I) :
    Crosses g (F.D i) e ↔ Crosses (upper F g) {i} e := by
  have iff (v) (hv : v ∈ F.I) : v ∈ F.D i ↔ F.top v = i :=
    ⟨top_eq hi,fun he => he ▸ located hv⟩
  simp only [Crosses,upper,Ends.rename,Function.comp_apply,mem_singleton,iff _ ha,iff _ hb]

theorem cross_out (hi : i ∈ F.R) (ha : g.a e ∈ F.I) (hb : g.b e ∈ F.I)
    (h : Crosses g (F.D i) e) : External F g e := by
  rw [root_cross hi ha hb] at h
  simp only [Crosses,upper,Ends.rename,Function.comp_apply,mem_singleton] at h
  exact fun eq => h.elim (fun z => z.2 (eq.symm.trans z.1)) (fun z => z.2 (eq.trans z.1))

end Tree
end
end GM
