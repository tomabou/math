import Rank2.Prime.FanRigid
import Rank2.Prime.Magnitude

/-! Shared-neighbor equations determine a single squared defect at each site of the active side. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

namespace Half
variable (hs : Half W)
include hs

theorem same (e : Edge W i k) (g : Edge W j k) : Positive W i ↔ Positive W j := by
  rw [hs.separated e,hs.separated g]

theorem far (hi : Positive W i ↔ Positive W j) (hne : i ≠ j) : Far W i j := by
  refine ⟨hne,?_⟩
  by_contra e
  have := hs.separated (show Edge W i j from e)
  tauto

theorem shared (e : Edge W i k) (g : Edge W j k) (hne : i ≠ j) : Far W i j :=
  hs.far (hs.same e g) hne

theorem inside (hi : Positive W i) (hj : Positive W j) (hne : i ≠ j) : Far W i j :=
  hs.far (iff_of_true hi hj) hne

theorem outside (hi : ¬Positive W i) (hj : ¬Positive W j) (hne : i ≠ j) : Far W i j :=
  hs.far (iff_of_false hi hj) hne

theorem apart (e : Edge W i k) (hi : Positive W i) : ¬Positive W k := (hs.separated e).mp hi

theorem alt (e : Edge W i k) (hi : ¬ Positive W i) : Positive W k :=
  Classical.byContradiction (fun h => hi ((hs.separated e).mpr h))

theorem sites (hg : Naji.Prime (Edge W)) (i : Fin m) :
    ∃ j, Far W i j ∧ (Positive W i ↔ Positive W j) := by
  obtain ⟨k,e⟩ := hg.has i
  obtain ⟨j,_,hne,g⟩ := hg.other k i (Ne.symm (hg.ne e))
  exact ⟨j,hs.shared e (hg.symm g) hne.symm,hs.same e (hg.symm g)⟩

theorem no_center (hg : Naji.Prime (Edge W)) : Cut.NoCenter W := by
  intro i h
  obtain ⟨j,hn,-⟩ := hs.sites hg i
  exact hg.symm (show Edge W j i from h j hn.1.symm) hn.2

theorem ratio (ha : Angles W) (e : Edge W i k) (g : Edge W j k) (hne : i ≠ j) :
    gap W i j ^ 2 / H W i k ^ 2 = gap W j i ^ 2 / H W j k ^ 2 := by
  rw [div_eq_div_iff (pow_ne_zero 2 e) (pow_ne_zero 2 g),← mul_pow,← mul_pow,
    mul_comm (gap W i j),mul_comm (gap W j i),
    eq_neg_of_add_eq_zero_left (ha (hs.shared e g hne) e g),neg_sq]

theorem square_good (hg : Naji.Prime (Edge W)) (hl : Lines W) (ha : Angles W) :
    letI := Classical.propDecidable
    Fan.Good (Edge W) (Positive W) (fun i j => if Positive W j then gap W i j ^ 2 else 0) := by
  classical
  refine ⟨hg,hs.separated,?_,?_⟩
  · intro i j l k hi ni e g
    by_cases h : Positive W j
    · have hh : Far W i k := ⟨fun e' => hs.apart e h (e' ▸ hi),not_not.mp ni⟩
      have hj : Far W i j := hs.inside hi h (fun eq => ni (eq ▸ e))
      have hl' := (hs.same g e).mpr h
      have hv : Far W i l := hs.inside hi hl' (fun eq => ni (eq ▸ g))
      simp only [h,hl',ite_true,hl hj hh e,hl hv hh g]
    · have hl' : ¬Positive W l := mt (hs.same g e).mp h
      simp [h,hl']
  · intro i j l k hi u v t hij hil hjl h1 h2
    have hj := (hs.same v u).mpr hi
    have hl' := (hs.same t u).mpr hi
    simp only [hi,hj,hl',ite_true] at h1 h2 ⊢
    apply (div_left_inj' (pow_ne_zero 2 u)).mp
    rw [hs.ratio ha u v hij,hs.ratio ha u t hil,h1,h2,hs.ratio ha v t hjl]


theorem gap_square_active (hg : Naji.Prime (Edge W)) (hl : Lines W) (ha : Angles W)
    (hi : Positive W i) (hj : Positive W j) (hk : Positive W k) (hn : i ≠ j) (hm : i ≠ k) :
    gap W i j ^ 2 = gap W i k ^ 2 := by
  classical
  simpa [hj,hk] using (hs.square_good hg hl ha).rigid hi hj hk hn hm

theorem representative (hg : Naji.Prime (Edge W)) (hi : Positive W i) (hn : Far W i j) :
    ∃ k, Positive W k ∧ Far W i k ∧ ∀ ⦃f : Fin m → Fin m → K⦄,
      (∀ ⦃x y⦄, Far W i x → Far W i y → Edge W x y → f i x = f i y) → f i j = f i k := by
  by_cases h : Positive W j
  · exact ⟨j,h,hn,fun _ _ => rfl⟩
  obtain ⟨k,e⟩ := hg.has j
  have hk := hs.alt e h
  have hm := hs.inside hi hk (fun he => hg.symm e (he ▸ hn.2))
  exact ⟨k,hk,hm,fun _ he => he hn hm e⟩

theorem gap_square (hg : Naji.Prime (Edge W)) (hl : Lines W) (ha : Angles W)
    (hn : Far W i j) (hm : Far W i k) : gap W i j ^ 2 = gap W i k ^ 2 := by
  by_cases hi : Positive W i
  · obtain ⟨u,hu,nu,eu⟩ := hs.representative hg hi hn
    obtain ⟨v,hv,nv,ev⟩ := hs.representative hg hi hm
    rw [eu (f := gap W) (fun _ _ h h' e => hl h h' e),ev (f := gap W) (fun _ _ h h' e => hl h h' e)]
    exact hs.gap_square_active hg hl ha hi hu hv nu.1 nv.1
  · unfold Positive at hi
    push Not at hi
    rw [hi j,hi k]

end Half


theorem Silent.lines (hw : Silent W (Support.all m)) : Lines W :=
  fun _ _ _ h h' e => hw.line_eq rfl rfl rfl h.2 h'.2 e

theorem Silent.angles (hw : Silent W (Support.all m)) : Angles W :=
  fun _ _ _ h e g => hw.angle_zero rfl rfl rfl h.2 e g

theorem Half.silent_gap (hs : Half W) (hg : Naji.Prime (Edge W))
    (hw : Silent W (Support.all m)) (hn : Far W i j) (hm : Far W i k) :
    gap W i j ^ 2 = gap W i k ^ 2 :=
  hs.gap_square hg hw.lines hw.angles hn hm

end Rank2.Prime
