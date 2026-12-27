import GeneralMatching.Perturb.Critical
import GeneralMatching.Twin.Variation

/-! 補題 4 の節点変数と価格変更。根の外へ出る元の辺だけが制約を必要とする。 -/
namespace GM
open Finset
noncomputable section

def outsideSet (F : Tree) (G : Network) :=
  G.E.filter fun e => F.top (G.a e) ≠ F.top (G.b e)

variable {F : Tree} {G : Network} {g : Ends} {i j v e : ℕ}

@[simp] theorem mem_outside : e ∈ outsideSet F G ↔ e ∈ G.E ∧ External F G.toEnds e :=
  mem_filter

theorem outside_sub (F : Tree) (G : Network) : outsideSet F G ⊆ G.E := filter_subset _ _

theorem bounds_I (eq : F.leaves = G.V) (he : e ∈ G.E) : G.a e ∈ F.I ∧ G.b e ∈ F.I := by
  obtain ⟨ha,hb⟩ := G.bounds _ he
  rw [←eq] at ha hb
  exact ⟨F.leaves_sub ha,F.leaves_sub hb⟩

variable {A : Type} [AddCommGroup A] {y c b r : ℕ → A}

def slack (F : Tree) (g : Ends) (c y : ℕ → A) (e : ℕ) := c e - charge F g y e

def delta (F : Tree) (b r : ℕ → A) (v : ℕ) := b (F.top v) - F.height r v
def adjust (F : Tree) (b r : ℕ → A) (i : ℕ) := slice F.R b i - r i
def updated (F : Tree) (y b r : ℕ → A) (i : ℕ) := y i + adjust F b r i

theorem charge_sub (F : Tree) (g : Ends) (y w : ℕ → A) (e : ℕ) :
    charge F g (fun i => y i-w i) e = charge F g y e - charge F g w e := by
  rw [charge,charge,charge,←sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by split <;> simp

theorem updated_sum (F : Tree) (y b r : ℕ → A) (g : Ends) (e : ℕ) :
    charge F g (updated F y b r) e = charge F g y e + charge F g (adjust F b r) e :=
  charge_add ..

theorem root_delta (hi : i ∈ F.R) (b r : ℕ → A) : delta F b r i = b i - r i := by
  rw [delta,Tree.own hi,Tree.height_root r hi]

theorem child_delta (hi : i ∈ F.I) (hj : j ∈ F.C i) (b r : ℕ → A) :
    delta F b r j = delta F b r i - r j := by
  rw [delta,delta,Tree.height_child r hi hj,Tree.same hi (Tree.child_in hi hj),sub_add_eq_sub_sub]

theorem outside_delta (ha : g.a e ∈ F.I) (hb : g.b e ∈ F.I) (he : External F g e)
    (b r : ℕ → A) :
    charge F g (adjust F b r) e = delta F b r (g.a e) + delta F b r (g.b e) := by
  unfold adjust
  rw [charge_sub,Tree.charge_root _ ha hb he,Tree.outside _ he]
  simp only [upper,Ends.rename,Function.comp_apply,delta]; abel

theorem inside_delta (he : ¬External F g e) (b r : ℕ → A) (ha : g.a e ∈ F.I)
    (hb : g.b e ∈ F.I) :
    charge F g (adjust F b r) e = -charge F g r e := by
  unfold adjust
  rw [charge_sub,Tree.charge_vanish (p:=slice F.R b) (fun _ _ hc =>
    if_neg (fun hr => he (Tree.cross_out hr ha hb hc))),zero_sub]

theorem adjust_sum (F : Tree) (b r : ℕ → A) :
    ∑ i ∈ F.I, adjust F b r i = (∑ i ∈ F.R, b i) - ∑ i ∈ F.I, r i := by
  unfold adjust slice
  rw [sum_sub_distrib,←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr F.roots]

variable [LinearOrder A] [IsOrderedAddMonoid A]

structure Shift (F : Tree) (G : Network) (c y b r : ℕ → A) : Prop where
  inc : ∀ i ∈ F.R, 0 ≤ b i
  dec : ∀ i ∈ F.I, 0 ≤ r i
  cap : ∀ i ∈ F.branch, r i ≤ y i
  limit : ∀ e ∈ outsideSet F G,
    delta F b r (G.a e) + delta F b r (G.b e) ≤ slack F G.toEnds c y e

theorem charge_pos (g : Ends) (h : ∀ i ∈ F.I, 0 ≤ r i) (e : ℕ) : 0 ≤ charge F g r e :=
  sum_nonneg fun _ hi => by split; exact h _ hi; exact le_rfl

theorem Shift.dual (h : Shift F G c y b r) (d : Dual F G c y) :
    Dual F G c (updated F y b r) := by
  refine ⟨d.vertices,d.odd,?_,?_⟩
  · intro i hi
    have pos : 0 ≤ slice F.R b i := by unfold slice; split; exact h.inc _ ‹_›; exact le_rfl
    rw [updated,adjust,←add_sub_assoc]
    exact sub_nonneg.mpr ((h.cap _ hi).trans (le_add_of_nonneg_right pos))
  · intro e he
    obtain ⟨ha,hb⟩ := bounds_I d.vertices he
    rw [updated_sum]
    by_cases ext : External F G.toEnds e
    · rw [outside_delta ha hb ext,add_comm]
      exact le_sub_iff_add_le.mp (h.limit _ (mem_outside.mpr ⟨he,ext⟩))
    · rw [inside_delta ext b r ha hb,←sub_eq_add_neg]
      exact (sub_le_self _ (charge_pos _ h.dec _)).trans (d.feasible _ he)

theorem Shift.homogeneous {b r : ℕ → ℝ} (h : Shift F G (0:ℕ → ℝ) 0 b r)
    (vertices : F.leaves = G.V) (odd : F.OddTree) {M} (full : Spans G M) :
    ∑ i ∈ F.R, b i ≤ ∑ i ∈ F.I, r i := by
  have dual : Dual F G (0:ℕ → ℝ) 0 :=
    ⟨vertices,odd,by simp,by simp [charge]⟩
  have w := (h.dual dual).weak full
  rw [show updated F (0:ℕ → ℝ) b r = adjust F b r from funext (fun _ => zero_add _),
    adjust_sum] at w
  exact sub_nonpos.mp (by simpa using w)

end
end GM
