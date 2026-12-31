import NR53.ReplayTurn
import NR53.IndexStack
import NR53.InspectSpread
import NR53.InspectLogNext
import NR53.BindFull
import NR53.BindDormant

/-! Detecting a large group requires only the old wide flag and a test for merging distinct groups. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Replay
open Matrix Finset Module Skew Skew.Hubs
open scoped Classical
open Packing Packing.Sample Packing.IndexStack Front Wedge.Recover
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] [Fintype H] {n p : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {i j : Fin n} {k h : H} {S : Set H}
  {M : Finset (Fin n)} {π ρ τ : Fin n → ℤ} {Y : H → Finset (Sample (Fin n))}
  {E : Finset (Sample (Fin n))} {q : Model M E} {b : Packing.Bind F} {d : IndexStack F}
  {Q : H → Tagged F (Fin n) (Fin p)} {A : Form F (Fin n → F)} {z : Fin n → F}

theorem contains_wide (e : k ∈ S) (h : R.Broad k) : IndexStack.wide j (domain R S) := by
  obtain ⟨i,l,f,g,d,v,r⟩ := Inspection.third_axis h j
  exact ⟨i,l,show R.ofAxis i ∈ S from f.symm ▸ e,show R.ofAxis l ∈ S from g.symm ▸ e,d,v,r⟩

theorem alone (u : ¬IndexStack.wide j (domain R S)) (m : k ∈ S) : k = R.ofAxis j := by
  by_contra b
  obtain ⟨l,t⟩ := R.exists_tip k
  have c : R.hub k ≠ j := fun e => b ((R.own k).symm.trans (congrArg R.ofAxis e))
  have g : R.tip l ≠ j := fun e => b (t.symm.trans (congrArg R.ofAxis e))
  have a : R.tip l ≠ R.hub k := by simpa only [t] using R.diff l
  exact u ⟨R.tip l,R.hub k,show R.ofAxis (R.tip l) ∈ S from t.symm ▸ m,
    show R.ofAxis (R.hub k) ∈ S from (R.own k).symm ▸ m,g,c,a⟩

theorem partition_size (a : R.ofAxis j ∈ S) :
    IndexStack.wide j (domain R S) ↔ R.Broad (R.ofAxis j) ∨ ∃ k ∈ S, k ≠ R.ofAxis j := by
  constructor
  · intro w
    by_cases y : ∃ k ∈ S, k ≠ R.ofAxis j
    · exact .inr y
    have l : ∀ i ∈ domain R S, R.ofAxis i = R.ofAxis j :=
      fun i m => by_contra fun n => y ⟨_,m,n⟩
    obtain ⟨i,k,u,v,di,dk,d⟩ := w
    have r := l i u
    have t := l k v
    left
    by_cases e : i = R.hub (R.ofAxis j)
    · exact ⟨j,k,rfl,t,di.symm.trans_eq e,d.symm.trans_eq e,dk.symm⟩
    by_cases f : k = R.hub (R.ofAxis j)
    · exact ⟨i,j,r,rfl,e,dk.symm.trans_eq f,di⟩
    exact ⟨i,k,r,t,e,f,d⟩
  rintro (t|⟨k,m,e⟩)
  · exact contains_wide a t
  exact by_contra fun l => e (alone l m)

/-! Order the live child samples at a reconstructed block, including the equal-row case. -/
section

structure Ordered (R : Hubs D H) (S : Set H) (j : Fin n) (M : Finset (Fin n)) : Prop
    extends Localized R S j where
  slim : Slim R (side M)
  favor : ∀ h ∈ S, R.Broad h → (∀ t ∈ S, R.Broad t → t = h) →
    D.c (R.hub h) ≠ 0 → ∃ l ∈ S, R.Broad l ∧ j = R.hub l
  grade : Graded D.B (side M) Bool.not
  mono : ∀ i, D.c i ≠ 0 → side M i = side M j
  clean : R.NoInside D.B

namespace Ordered
variable (a : Ordered R S j M)
include a

theorem marked (w : IndexStack.wide j (domain R S)) :
    ((rangeOf R S (side M) j).1 ∩ M).Nonempty := by
  suffices ∃ i, R.ofAxis i ∈ S ∧ side M i = true by
    obtain ⟨i,t,v⟩ := this
    exact ⟨i,mem_inter.mpr ⟨range_mem.mpr t,of_decide_eq_true v⟩⟩
  rcases (partition_size a.pin).mp w with e|⟨k,m,d⟩
  · obtain ⟨i,t,v⟩ := e.has_mark a.slim
    exact ⟨i,by rw [t];exact a.pin,v⟩
  have b := a.toLocalized.block.has_row (k:=R.ofAxis j) (h:=k) a.pin a.grade
  rw [a.toLocalized.family] at b
  exact b m d.symm

theorem shared (m : k ∈ S) (f : R.Broad k)
    (e : (Packing.point R (side M) k).1 ∩ M = (rangeOf R S (side M) j).1 ∩ M) :
    j = R.hub k ∨ (side M (R.hub k) = true ∧ side M j = false) := by
  refine a.toLocalized.reuse a.slim a.favor a.grade a.mono m f a.clean ?_
  intro i v r
  have u : i ∈ (rangeOf R S (side M) j).1 ∩ M :=
    mem_inter.mpr ⟨range_mem.mpr v,of_decide_eq_true r⟩
  rw [← e] at u
  exact point_mem.mp (mem_inter.mp u).1

theorem before (m : k ∈ S) (f : R.Broad k) :
    Sample.le M (Packing.point R (side M) k) (rangeOf R S (side M) j) := by
  apply Sample.advance (fun i e => range_mem.mpr (by rw [point_mem.mp e];exact m))
  intro e
  exact (a.shared m f e).imp_left (fun u => congrArg (side M) u.symm)

theorem same (m : k ∈ S) (f : R.Broad k)
    (e : color M (Packing.point R (side M) k) = color M (rangeOf R S (side M) j)) :
    j = R.hub k := by
  have p : side M (R.hub k) = side M j := congrArg Prod.snd e
  rcases a.shared m f (congrArg Prod.fst e) with u|⟨v,d⟩
  · exact u
  exact (Bool.false_ne_true (d.symm.trans (p.symm.trans v))).elim

end Ordered

end

/-! A local set of previously verified slots suffices for one block. The histories of disjoint groups outside the set are immaterial. -/
section

structure Prior (b : Packing.Bind F) (R : Hubs D H) (S : Set H) (M : Finset (Fin n))
    (Q : H → Tagged F (Fin n) (Fin p)) (π τ : Fin n → ℤ) (Y : H → Finset (Sample (Fin n))) : Prop where
  past : ∀ k ∈ S, Past M (Packing.point R (side M) k) (Y k)
  broad : ∀ k ∈ S, Packing.point R (side M) k ∈ Y k ↔ R.Broad k
  valid : ∀ k ∈ S, ∀ {E : Finset (Sample (Fin n))} (q : Model M E),
    Inside M E (Packing.point R (side M) k) (Y k) →
    Entry q (Packing.point R (side M) k) (Y k) (Q k) (R.hub k) π τ
      (b.slot (R.hub k).val) b.pages (takenPages b.2.1)

theorem prior {ht : Fin n → ℕ}
    (m : ∀ k ∈ S, memory d M τ π (R.hub k) (ht (R.hub k)) {i | R.ofAxis i = k} (Q k))
    (live : ∀ i : Fin n, b.slot i.val = d.2.1 i.val (ht i))
    (old : b.2.1.2.2 = d.2.2) (len : b.2.1.1 = d.1) :
    ∃ Y, Prior b R S M Q π τ Y := by
  unfold memory at m
  choose! Y h r v using m
  refine ⟨Y,fun k e => ?_,fun k e => ?_,fun k e _ q l => ?_⟩
  · simpa only [node_eq] using h k e
  · simpa only [node_eq,wide_eq] using r k e
  have u := v k e q
  rw [node_eq] at u
  have z : used d = takenPages b.2.1 := by unfold used takenPages;rw [len]
  rw [live]
  have t := u l
  rw [← old,z] at t
  exact t.keep b.keep Set.Subset.rfl

namespace Prior
variable (a : Ordered R S j M) (r : Prior b R S M Q π τ Y)
include r

theorem group : Sample.Parts M S (Packing.point R (side M)) Y :=
  ⟨r.past,fun _ _ _ _ e => points_disjoint e⟩

theorem empty (h : ¬IndexStack.wide j (domain R S)) (l : k ∈ S) : Y k = ∅ :=
  (r.past _ l).last.resolve_right (fun e => h (contains_wide l ((r.broad _ l).mp e)))

include a
theorem up (k) (l : k ∈ S) (e : Packing.point R (side M) k ∈ Y k) :
    Sample.le M (Packing.point R (side M) k) (rangeOf R S (side M) j) :=
  a.before l ((r.broad k l).mp e)

theorem formed (q : Model M E) (h : IndexStack.wide j (domain R S))
    (v : Inside M E (rangeOf R S (side M) j) (spanLog R S (side M) j Y)) :
    Formed q R S (side M) j Q π τ Y (fun k => b.slot (R.hub k).val) b.pages (takenPages b.2.1) :=
  ⟨⟨fun k l => r.valid k l q (r.group.child l v (r.up a k l))⟩,
    a.marked h,fun _ => decide_eq_true_iff,r.up a,v⟩

end Prior

end

/-! Read a key and its continuation flag from the bounded survey without constructing the history as a data object. -/
section
variable {G : R.Resolution}
namespace Prior

section
variable (a : Ordered R S j M) (r : Prior b R S M Q π τ Y)
  (u : Survey.Matches b.1 R S j (side M) (fun k => (b.slot (R.hub k).val).head.1))
  (c : Formed q R S (side M) j Q π τ Y (fun k => b.slot (R.hub k).val) b.pages (takenPages b.2.1))

include u

theorem keyGood : modeKey M R (side M) S j (fun k => b.slot (R.hub k).val)
    (b.1.keyAt b.1.hits j.val) := by
  have m : ∀ i, side M i = true ↔ i ∈ M := fun _ => decide_eq_true_iff
  intro k t
  rw [Survey.key_test u m t, Survey.parent_rows u m, Survey.child_rows u m]
  rfl

include a
theorem mixed : b.1.mixed j.val = true ↔ ∃ k ∈ S, k ≠ R.ofAxis j := by
  have d : b.1.mixed j.val = false ↔ ∀ k ∈ S, k = R.ofAxis j := by
    rw [Survey.mixed_iff u a.pin]
    constructor
    · intro e k h
      have v : R.hub k ∈ {i | R.ofAxis i ∈ S} := by
        change R.ofAxis (R.hub k) ∈ S
        rwa [R.own]
      rw [e] at v
      exact (R.own k).symm.trans v
    exact fun l => Set.ext fun i => ⟨l _,fun e => by
      change R.ofAxis i ∈ S
      rw [show R.ofAxis i = R.ofAxis j from e];exact a.pin⟩
  rw [← Bool.not_eq_false,d]
  push Not
  rfl

include r
theorem detected (q : Model M E)
    (e : Entry q (Packing.point R (side M) (R.ofAxis j)) (Y (R.ofAxis j)) (Q (R.ofAxis j))
      (R.hub (R.ofAxis j)) π τ (b.slot (R.hub (R.ofAxis j)).val) b.pages (takenPages b.2.1)) :
    b.bigger j.val = true ↔ IndexStack.wide j (domain R S) := by
  rw [Packing.Bind.bigger,Packing.Bind.at_source (x:=b) u,Bool.or_eq_true,
    partition_size a.pin,e.bit,r.broad _ a.pin,mixed a u]

include c
omit r in
theorem stay (s : b.1.stays j.val = true) : c.Same (R.ofAxis j) ∧ R.hub (R.ofAxis j) = j := by
  obtain ⟨e,t,y⟩ := (Packing.Bind.touched (x:=b) u a.pin (M:=M) (fun _ => decide_eq_true_iff)).mp s
  exact ⟨⟨a.pin,(c.valid _ a.pin).bit.mp t,Prod.ext y (congrArg (side M) e)⟩,e⟩

theorem fresh (s : b.1.stays j.val ≠ true) : c.start := by
  intro k h e v
  have t := a.same h ((r.broad _ h).mp e) v
  have g : k = R.ofAxis j := (R.own k).symm.trans (congrArg R.ofAxis t.symm)
  apply s
  apply (Packing.Bind.touched (x:=b) u a.pin (M:=M) (fun _ => decide_eq_true_iff)).mpr
  rw [← g]
  exact ⟨t.symm,(c.valid _ h).bit.mpr e,congrArg Prod.fst v⟩

end

/-! Verify the actual indexed entry for either a binary exchange or an internal postorder write. -/
section
variable (a : Ordered R S j M) (r : Prior b R S M Q π τ Y)
  (u : Survey.Matches b.1 R S j (side M) (fun k => (b.slot (R.hub k).val).head.1))
  (t : RowStep G (R.ofAxis j) j (side M) Q π ρ τ (b.cards j.val) b.2.2.2.2 b.coeff A z)
  (w : wideAt b.2.2.1 j.val = true)

include a r u t w

theorem pair (q : Model M E) (l : ¬IndexStack.wide j (domain R S)) :
    Entry q (rangeOf R S (side M) j) ∅ (mount G (R.ofAxis j) j z A Q) j ρ τ
      (b.slots j.val) b.pages (takenPages b.result) := by
  have c := r.empty l a.pin
  have h := r.valid _ a.pin q (by rw [c];exact ⟨empty_subset _,fun e => (notMem_empty _ e).elim⟩)
  have y := (r.detected a u q h).not.mpr l
  rw [c] at h
  have e : rangeOf R S (side M) j = ((Packing.point R (side M) (R.ofAxis j)).1,side M j) := by
    refine Prod.ext ?_ rfl
    change (rangeOf R S (side M) j).1 = (Packing.point R (side M) (R.ofAxis j)).1
    ext i
    rw [range_mem,point_mem]
    exact ⟨alone l,fun v => by rw [v];exact a.pin⟩
  have h₀ := Entry.binary_change (R:=R) (G:=G) (k:=R.ofAxis j) (Q:=Q) (f:=z) (A:=A)
    (ρ:=ρ) h (G.eqv.refl _) t.piv (point_mem.mpr rfl)
    (fun _ v => t.clean _ _ (point_mem.mp v)) (side M j)
  rw [Packing.Bind.at_slot (x:=b) u,Packing.Bind.change,ite_eq_left w,ite_eq_right y,e,
    Packing.Bind.asPair,Packing.Bind.at_source (x:=b) u,u.old_at]
  exact h₀.keep (fun _ _ => rfl) b.protect

set_option maxHeartbeats 1000000 in
theorem full (q : Model M E) (l : IndexStack.wide j (domain R S))
    (v : Inside M E (rangeOf R S (side M) j) (spanLog R S (side M) j Y))
    (g : {k | G.together (R.ofAxis j) k} = S)
    (pos : 0 < b.2.1.1) (lim : n ≤ 4 * (massOf M + p + 1)) (nam : p ≤ n) :
    Entry q (rangeOf R S (side M) j) (spanLog R S (side M) j Y) (mount G (R.ofAxis j) j z A Q)
      j ρ τ (b.slots j.val) b.pages (takenPages b.result) := by
  subst S
  have c := r.formed a q l v
  have y := (r.detected a u q (c.valid _ a.pin)).mpr l
  exact Packing.Bind.full_entry (x:=b) (G:=G) (pin:=j) u t c (keyGood (b:=b) u) pos lim nam w y
    (stay a u c) (r.fresh a u c)

theorem write {ht : ℕ} (l : d.1 = b.result.1) (k : d.2.2 = b.pages)
    (p₀ : d.2.1 j.val ht = b.slots j.val)
    (g : {k | G.together (R.ofAxis j) k} = S)
    (pos : 0 < b.2.1.1) (lim : n ≤ 4 * (massOf M + p + 1)) (nam : p ≤ n) :
    memory d M τ ρ j ht (domain R S) (mount G (R.ofAxis j) j z A Q) := by
  have m : used d = takenPages b.result := by unfold used takenPages;rw [l]
  have x : node M j (domain R S) = rangeOf R S (side M) j := rfl
  unfold memory
  rw [m,p₀,k,x]
  by_cases big : IndexStack.wide j (domain R S)
  · exact ⟨_,r.group.join (a.marked big) (r.up a),iff_of_true (mem_insert_self _ _) big,
      fun q v => r.full a u t w q big v g pos lim nam⟩
  exact ⟨∅,atom _ _,iff_of_false (notMem_empty _) big,fun q _ => r.pair a u t w q big⟩

end

end Prior
end

end NR53.Wedge.Replay
