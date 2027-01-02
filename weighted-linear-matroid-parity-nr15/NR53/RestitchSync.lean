import NR53.RestitchPass
import NR53.HeavyCounts

/-! The numerical bids are computed on the original axes. The following predicate relates those axes, including their exact widths, to the retained parts. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Restitch
open Matrix Finset Skew Wedge Front Phys Refill Packing
variable {F : Type} [Field F] [DecidableEq F] {n p o r m : ℕ}
  {x : Refill.File F} {i j : Fin n} {tip : Mem ℕ}
  {ι : Type*} {T : ι → ℝ}
open Wedge.Spin
open scoped Classical
variable {α : Spin.Structure (Fin n)} {π q s : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {L X : Set (Fin n)} {σ : Session F (Fin n)} {D : Postorder.Job F}
  {g : Fin n ≃ Fin D.width} {κ : Archive F (Fin n)} {k : ℕ}
variable {e : Fin m ↪ Fin n} {a h : Fin m}

section

def masksOf (c : Replace.Packet F) : Grid Bool :=
  tab (fun _ => false) c.1 (fun i => (c.2.1.2 i).2.2.2.2)

def archived (κ : Archive F (Fin n)) (e : Fin m ↪ Fin n) (o : ℕ) (i : Fin m) :=
  (Heavy.prefixAt κ.width (masksOf κ.packet) o).2.1 (κ.axes (e i)).val

theorem masks_next (D : Postorder.Job F) :
    masksOf D.refreshed = D.rankInput.2 := by
  funext i
  change tab (fun _ => false) D.count (fun k => (D.newFlags k).2.2.2.2) i =
    tab (fun _ => false) D.count (fun k => (D.flags k).2.2.2.2) i
  by_cases h : i < D.count
  · simp only [tab_in _ _ h,Postorder.Job.newFlags,Postorder.Job.actions]
  simp [tab,h]

def slotsAt (D : Postorder.Job F) (g : Fin n ≃ Fin D.width) (e : Fin m ↪ Fin n)
    (o : ℕ) (i : Fin m) :=
  (Heavy.prefixAt D.width D.rankInput.2 o).2.1 (g (e i)).val

theorem archived_next (D : Postorder.Job F) (g : Fin n ≃ Fin D.width) (e : Fin m ↪ Fin n) :
    archived (D.next g) e = slotsAt D g e := by
  funext o i
  change (Heavy.prefixAt D.width (masksOf D.refreshed) o).2.1 (g (e i)).val = _
  rw [masks_next]
  rfl

structure Chart (x : Refill.File F) (D : Postorder.Job F) (g : Fin n ≃ Fin D.width)
    (e : Fin m ↪ Fin n) : Prop where
  count : x.count = D.count
  cover : ∀ k < x.count, ∀ j : Fin D.width, D.rankInput.2 k j.val = true →
    ∃ i, g (e i) = j
  matchAt : ∀ k < x.count, ∀ i, D.rankInput.2 k (g (e i)).val = true ↔ Selected x m k i

theorem rank_mask (d : k < D.count) (i : Fin n) :
    D.rankInput.2 k (g i).val = true ↔ (D.session g).group k i := by
  change tab (fun _ => false) D.count (fun k => (D.flags k).2.2.2.2) k (g i).val = true ↔
    (D.actions k).1 (g i).val = true
  simp only [Postorder.Job.actions,tab_in _ _ d]

theorem chart (l : x.count = D.count) (u : L ⊆ Set.range e)
    (z : ∀ k < x.count, ∃ a, Pass x (D.session g) e L k a) : Chart x D g e := by
  constructor
  · exact l
  · intro k h j w
    obtain ⟨a,b⟩ := z k h
    obtain ⟨t,rfl⟩ := g.surjective j
    obtain ⟨i,rfl⟩ := u (b.inner _ ((rank_mask (h.trans_eq l) _).mp w))
    exact ⟨i,rfl⟩
  intro k h i
  obtain ⟨a,b⟩ := z k h
  exact (rank_mask (h.trans_eq l) _).trans (b.area i).symm

namespace Chart
variable (c : Chart x D g e)
include c

theorem tally (h : k < x.count) :
    Heavy.size D.width (D.rankInput.2 k) = {i | Selected x m k i}.ncard :=
  Heavy.count (e:=fun i => g (e i)) (g.injective.comp e.injective)
    (c.matchAt _ h) (c.cover _ h)

theorem width_at (b : k ≤ x.count) (i : Fin m) :
    (Heavy.prefixAt D.width D.rankInput.2 k).1 (g (e i)).val = extent x m i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Heavy.prefixAt,Heavy.size_next (g (e i)).isLt,c.tally b,
        ih (Nat.le_of_succ_le b),extent,if_congr (c.matchAt _ b i) rfl rfl]

theorem late (h : k < x.count) (i : Fin m) :
    Heavy.late (D.rankInput.2 k) (Heavy.size D.width (D.rankInput.2 k))
      (Heavy.prefixAt D.width D.rankInput.2 k) (g (e i)).val = true ↔ LateAt x m k i := by
  simp only [Heavy.late,Bool.and_eq_true,c.matchAt k h,decide_eq_true_eq,c.tally h,
    c.width_at h.le,LateAt]

theorem ordered (test : ∀ k < x.count, ∀ j : Fin m, (x.flags k).1 = j.val →
    ∀ i : Fin m, Selected x m k i →
      x.price m k i = x.price m k j → x.vectors k i.val ≠ 0 →
      extent x m i k ≤ extent x m j k ∧ (extent x m i k = extent x m j k →
        (favored x m i k → favored x m j k) ∧
        (¬ favored x m j k → slotsAt D g e k i ≤ slotsAt D g e k j))) :
    Ordering x m (slotsAt D g e) := by
  refine ⟨?_,?_,?_,test⟩
  · intro o _ i j h
    exact e.injective (g.injective ((Heavy.order D.width D.rankInput.2 o).inj h))
  · intro o v i j h t
    exact Heavy.prior (Heavy.order D.width D.rankInput.2 o) (q:=D.rankInput.2 o)
      (g (e i)).isLt (g (e j)).isLt (Bool.eq_iff_iff.mpr
        ((c.late v i).trans (h.trans (c.late v j).symm))) t
  intro o v i j h t
  exact Heavy.behind (Heavy.order D.width D.rankInput.2 o) (q:=D.rankInput.2 o)
    (g (e i)).isLt (g (e j)).isLt
    (Bool.eq_false_iff.mpr (mt (c.late v i).mp h)) ((c.late v j).mpr t)

end Chart

end

/-! Track both the price and the priority flag through all common records. No equality of unused prices is needed. -/
def Synced (x : Refill.File F) (σ : Session F (Fin n)) (e : Fin m ↪ Fin n)
    (L : Set (Fin n)) (k : ℕ) :=
  ∀ i, e i ∈ L → x.price m k i = σ.charge k (e i) ∧ (favored x m i k ↔ σ.head k (e i))

theorem Pass.advance (b : Pass x σ e L k a) (u : L ⊆ Set.range e)
    (y : Synced x σ e L k) : Synced x σ e L (k+1) := by
  intro i t
  obtain ⟨p,h⟩ := y i t
  rw [σ.price_at b.valid b.old,σ.head_at b.valid b.old,favored]
  by_cases w : Selected x m k i
  · rw [ite_eq_left ((b.area i).mp w),ite_eq_left ((b.area i).mp w),ite_eq_left w]
    constructor
    · have d : (x.flags k).2.2.2.2 i.val = true := w
      change (x.write i.val k (x.cell i.val k)).2.1 = _
      simp only [File.write,d,ite_true,decide_eq_true_eq,b.pin,b.length,Fin.val_inj,
        stretch,e.injective.eq_iff]
      change (if i = a then x.price m k i + σ.duration k else x.price m k i - σ.duration k) = _
      simp only [p,eq_comm (a:=i) (b:=a)]
    rw [b.pin,Fin.val_inj,e.injective.eq_iff,b.count u]
    by_cases z : i = a
    · subst i;simp
    simp [z,Ne.symm z]
  have t₀ := mt (b.area i).mpr w
  rw [ite_eq_right t₀,ite_eq_right t₀,ite_eq_right w]
  exact ⟨by rw [← p,File.price,File.price,skipped w],h⟩

theorem Played.ordering (z : Played κ L π) (w : Crop.Slots e κ (Refill.tag x m))
    (u : L ⊆ Set.range e) (f : ∀ i, e i ∈ L → x.table.2 i.val = π (e i)) :
    Ordering x m (archived κ e) := by
  obtain ⟨D,g,rfl,y,r⟩ := z
  have l : x.count = D.count := w.length
  have z (k) (h : k < x.count) := pass w u (r k (h.trans_eq l))
  have s (k) (h : k ≤ x.count) : Synced x (D.session g) e L k := by
    induction k with
    | zero =>
      intro i a
      exact ⟨(f i a).trans (y _ a).symm,iff_of_false id Bool.false_ne_true⟩
    | succ k ih =>
      obtain ⟨a,b⟩ := z k h
      exact b.advance u (ih (Nat.le_of_succ_le h))
  rw [archived_next]
  have t := chart l u z
  apply t.ordered
  intro k h j a i mem d v
  obtain ⟨a₀,b⟩ := z k h
  have eq : j = a₀ := Fin.ext (a.symm.trans b.pin)
  subst j
  have z₀ := s k h.le
  have r₀ := z₀ i (b.inner _ ((b.area i).mp mem))
  have q₀ := z₀ a₀ (b.inner _ ((b.area a₀).mp b.held))
  have y₀ := b.step i mem (r₀.1.symm.trans (d.trans q₀.1)) v
  let head := fun i => (Replace.Adaptive.guides D.arg k).2 (g (e i)).val
  change Heavy.score D.width (D.bids k (g (e i)).val) (head i) ≤
    Heavy.score D.width (D.bids k (g (e a₀)).val) (head a₀) at y₀
  have a₁ : D.bids k = Heavy.bids D.width (Heavy.prefixAt D.width D.rankInput.2 k) :=
    Heavy.stored (h.trans_eq l) D.width D.rankInput.2
  rw [a₁] at y₀
  have key := Heavy.compare (Heavy.order D.width D.rankInput.2 k)
    (g (e i)).isLt (g (e a₀)).isLt y₀
  rw [t.width_at h.le,t.width_at h.le] at key
  refine ⟨key.1,fun eq => ⟨fun hi => q₀.2.mpr ((key.2 eq).1 (r₀.2.mp hi)),fun hj => ?_⟩⟩
  exact (key.2 eq).2 (Bool.eq_false_iff.mpr (mt q₀.2.mpr hj))

theorem Played.transfer (z : Played κ L π) (w : Crop.Slots e κ (Refill.tag x m))
    (u : L ⊆ Set.range e) (f : ∀ i, e i ∈ L → x.table.2 i.val = π (e i)) :
    Priority x m := by
  exact (z.ordering w u f).priority

end NR53.Branched.Restitch
