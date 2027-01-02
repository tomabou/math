import NR53.InitLabPeriodBroad
import NR53.PeelTraverse
import NR53.ShrinkSlots
import NR53.FilePage
import NR53.PeelLicense
import NR53.PressAfter
import NR53.RestartRange
import NR53.ReaderRunReask
import NR53.RescanSize
import NR53.InitLabPeriodCurrent
import NR53.InitLabPeriodLaunchInput
import NR53.FleetHeight
import NR53.ArchiveTail
import NR53.QuotaSource

/-! A level above the bottom is witnessed by a concrete surviving push. Every axis in that push has the same suffix of enclosing branches. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Front Phys Wedge Spin Spin.Fold Refill Restitch
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m d o k i j p r : ℕ} {x : Refill.File F} {y : Cabinet F}
namespace Bound
namespace Broad

theorem support (g : Slim.Nested x) (bound : k ≤ x.count)
    (hi : i < x.width) (p : d < Fast.depth x i k) :
    ∃ o < k, Fast.touches x o i = true ∧
      ∀ j < x.width, Fast.touches x o j = true →
        d < Fast.depth x j k ∧ pinAt x k d j = pinAt x k d i := by
  induction k generalizing d with
  | zero => exact (Nat.not_lt_zero d p).elim
  | succ k ih =>
    have lim : k ≤ x.count := Nat.le_of_succ_le bound
    by_cases h : Fast.touches x k i = true
    · rw [Fast.depth_add h] at p
      cases d with
      | zero =>
        refine ⟨k,Nat.lt_succ_self _,h,fun j _ v => ?_⟩
        rw [Fast.depth_add v]
        exact ⟨Nat.succ_pos _,(Fast.head_add v).trans (Fast.head_add h).symm⟩
      | succ d =>
        have l := Nat.lt_of_succ_lt_succ p
        obtain ⟨o,lo,u,q⟩ := ih lim l
        refine ⟨o,lo.trans (Nat.lt_succ_self _),u,?_⟩
        intro j hj v
        have hh := g.up o k lo.le bound i hi u h j hj v
        obtain ⟨b,r⟩ := q j hj v
        rw [Fast.depth_add hh,add hh b,add h l]
        exact ⟨Nat.succ_lt_succ b,r⟩
    rw [Fast.depth_skip h] at p
    obtain ⟨o,lo,u,q⟩ := ih lim p
    refine ⟨o,lo.trans (Nat.lt_succ_self _),u,?_⟩
    intro j hj v
    have hh : Fast.touches x k j ≠ true := fun f => h (g.up o k lo.le bound j hj v f i hi u)
    rw [Fast.depth_skip hh,skip hh,skip h]
    exact q j hj v

/-! Convert nonbinary masks of a physical file to nonbinary positive cells, retaining the actual cabinet names at depth zero. -/
theorem height_eq (w : i < x.width) (t : y.2 = x.towers) :
    Bands.Level.depth y i = Fast.depth x i x.count := by
  rw [Bands.Level.depth,t,File.towers,tab_in _ _ w,File.line,tab_in _ _ w]
  rfl

theorem level_eq (w : i < x.width) (h : y.1.1.1.1.2.1 = x.heads) (t : y.2 = x.towers) :
    Bands.Level.label y i d = pinAt x x.count d i := by
  rw [Bands.Level.label,pinAt,h,height_eq w t,t,File.heads,tab_in _ _ w,
    File.towers,tab_in _ _ w,File.line,tab_in _ _ w]
  rfl

theorem of_file (sz : n = x.width) (h : y.1.1.1.1.2.1 = x.heads)
    (t : y.2 = x.towers) (g : Slim.Nested x)
    (w : Reduce.Peel.Wide n x.tape) : Broad n y := by
  intro d j lit l bad
  have j₀ : j.val < x.width := j.isLt.trans_eq sz
  have a := lit.2
  rw [height_eq j₀ t] at l
  rw [level_eq j₀ h t] at a
  obtain ⟨o,u,m,k⟩ := support g le_rfl j₀ l
  apply w o u
  refine tiny_subset bad ?_ ⟨j,m⟩
  intro i v
  have i₀ := i.isLt.trans_eq sz
  obtain ⟨b,c⟩ := k i.val i₀ v
  exact ⟨(b.trans_eq (height_eq i₀ t).symm).le,(level_eq i₀ h t).trans (c.trans a)⟩

/-! Transfer the lower bound on the size of masks through a postorder update and a complete reindexing. -/
section
open Reduce.Peel
variable {t t' : Replace.Packet F} {e : Fin m ↪ Fin n}

theorem reindex (f : Spin.Crop.Slots e (orderTag n t) (orderTag m t'))
    (p : ∀ k < t.1, zone n t k ⊆ Set.range e) (w : Wide n t) : Wide m t' := by
  intro k h bad
  have b : k < t.1 := h.trans_eq f.length
  have a : zone n t k = e '' (zone m t' k) := by
    ext i
    constructor
    · intro v
      obtain ⟨j,rfl⟩ := p k b v
      exact ⟨j,(f.zone k b j).mpr v,rfl⟩
    rintro ⟨j,u,rfl⟩
    exact (f.zone k b j).mp u
  apply w k b
  obtain ⟨i,j,two⟩ := bad
  exact ⟨e i,e j,by rw [a,two,Set.image_pair]⟩

theorem transfer {x : Shrink F} {side : Fin n → Bool} (a : Assign x.1 e side)
    (p : Function.Surjective e) (w : Wide n x.2.2) : Wide x.width x.archive := by
  rw [Shrink.width,a.size]
  exact reindex (a.slots (x:=x)) (fun _ _ _ _ => p _) w

theorem keep {v : Revision F} (w : Wide n t) : Wide n (transition (v,t)).2.1 := by
  intro k h
  let j := orderJob v t
  have l : k < j.count := h
  have e : zone n (transition (v,t)).2.1 k = zone n t k := by
    ext i
    change (j.newFlags k).2.2.2.2 i.val = true ↔ _
    rw [Postorder.Job.newFlags,tab_in _ _ l,Postorder.Job.actions,tab_in _ _ l]
    rfl
  rw [e]
  exact w k h

end

/-! An empty revision retains every axis. Its new order is a bijective relabeling of the peeled tape. -/
section
open Restart Ordinary Phase
variable {h : ℕ} {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}
  {J K : Selection p} {S : Selection r} {z : Depot F}
  {b : Tableau F} {v : Addr} {l u : Answer} {d₀ : Packing.IndexStack F}

theorem onto {τ : Reprice.Task (Ordinary.Name p S) n} (e : S ⊆ S) :
    Function.Surjective (injectName τ e) := by
  intro i
  obtain ⟨⟨j|j,t⟩,rfl⟩ := τ.place.surjective i
  · exact ⟨(.inl j,t),rfl⟩
  exact ⟨(.inr j,t),rfl⟩

theorem complete_copy {τ : Reprice.Task (Ordinary.Name p S) n} {e : S ⊆ S}
    {d : Request F} (c : Locates d.1 ((layout τ).restrict e) (injectName τ e))
    (w : Reduce.Peel.Wide n d.2.2) : Reduce.Peel.Wide (copy d).1.width (copy d).1.archive := by
  obtain ⟨f,b,r⟩ := c.inside d.2.1.1.2.1
  have p : Function.Surjective f := by
    intro i
    change i ∈ Set.range f
    rw [r]
    exact onto e i
  exact transfer (x:=(copy d).1) b p w

set_option maxHeartbeats 1200000 in
theorem sheet_wide (a : Branched.Full A w L J S l (z,b,v) d₀)
    (c : Masks u K S) (e : Tight A w L J S K S) :
    let y := copy (sent (sheet r p z v l u b))
    Reduce.Peel.Wide y.1.width y.1.archive := by
  obtain ⟨n,τ,C,s,h,g,_,_⟩ := a.shared
  obtain ⟨_,t,_⟩ := normalized_license a c e
  have wide := t.2.2.1
  rw [h.filed.length] at wide
  dsimp only
  rw [sent_eq,h.filed.length]
  let y := transition (revision n r p v l u (normalized z b).1,(normalized z b).2)
  exact complete_copy (d:=request r p z v u y) (locates h.filed g.names c e.sub) (keep wide)

end

/-! Normalize an ordinary state by applying an empty physical exchange. Both selections and the settings are unchanged. -/
section
open Restart Ordinary Phase Substitute.Pool
variable {a : Settings} {A : Mat F a.1.1 a.1.2}
  {w : Fin a.1.2 → ℤ} {L : Prices a.1.1 d} {z : State F} {N : ℕ}

section

def plain (a : Settings) (z : State F) :=
  sheet a.1.1 a.1.2 z.2.1.1 z.2.1.2.2 z.1 z.1 z.2.1.2.1

def clean (a : Settings) (z : State F) : State F := (z.1,resume (plain a z))
def slots (a : Settings) (z : State F) := slotInput (plain a z)

theorem masked : Masks z.1 (selected a z) (live a z) :=
  ⟨fun _ => chosen_iff.symm,fun _ => chosen_iff.symm⟩

variable (q : Current a A w L z)
include q

theorem fits : Slim.Fits (slots a z) :=
  slots_fit q.full q.ordered masked (Tight.refl q.valid.basis)

theorem access : Window.Access (query a (clean a z)) (slots a z) :=
  Window.access_sheet (plain a z) _ _ _ _ (fits q)

theorem after : Current a A w L (clean a z) ∧ height (clean a z) ≤ height z ∧
    width (clean a z) ≤ width z := by
  obtain ⟨_,b,g,r,l⟩ := resumes q.full q.ordered masked (Tight.refl q.valid.basis)
  have s : Rounds.Summed (clean a z).2.1.1 := Rounds.summed_after (rejoin (along (plain a z)))
  exact ⟨⟨q.valid,b,g,s,(Nat.mul_le_mul_left 5 r).trans q.rows,q.entry⟩,r,l⟩

theorem space (h : Room a z N) : Room a (clean a z) N := by
  obtain ⟨_,b,c⟩ := after q
  obtain ⟨g,s,u,t,j⟩ := h
  constructor <;> omega

set_option maxHeartbeats 1400000 in
theorem broad : Broad (width (clean a z)) (cabinet (clean a z)) := by
  have j := fits q
  have k := sheet_wide q.full masked (Tight.refl q.valid.basis)
  exact of_file (x:=(slots a z).1.1.1.1) rfl rfl (access q).towers j.nested k

end

/-! Bound all initialized pile heights and the total number of positive branches after normalization. -/
section
variable (q : Current a A w L z)

include q

theorem small : (rejoin (along (plain a z))).1.count ≤ 10*width z :=
  (resumed_count (plain a z)).trans (q.full.tenfold q.ordered)

theorem supports (r : Room a z N) : Supports (clean a z) N := by
  have w : width z ≤ N := by have := r.span; omega
  constructor
  · have u : Branched.branches (clean a z).2.1.1 ≤ 10*width z :=
      (resumed_branches (plain a z)).trans (q.full.tenfold q.ordered)
    exact u.trans (by omega)
  intro i
  have e := (Front.Archive.file_towers (rejoin (along (plain a z))).1 i.val).2
  exact (e.trans (small q)).trans (by nlinarith)

end

end

end Broad
end Bound

end NR53.Branched.Rescan.Period
