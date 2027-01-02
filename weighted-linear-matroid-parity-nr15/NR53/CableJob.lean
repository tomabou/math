import NR53.CableExact
import NR53.CableRead
import NR53.CableOldStep

/-! Specification of an archive of runs. The uncompressed job is a proof witness. Its full array is not an argument of the batched calculation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder
open Finset Matrix Module Skew Wedge Wedge.Spin Nested
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
  {o j t : ℕ}
variable {x : Job F} {e : I ≃ Fin x.width}
  {Δ : Set I} {Z W : List I} {K A : Form F (I → F)} {π p s : I → ℤ}
  {α : Structure I} {P₀ : FamilyOut F I} {r : Bool}
  {A₀ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
open Replace
variable {y : Job F} {g : I ≃ Fin y.width} {cut len : ℕ → ℕ} {lag : Grid ℤ}
  {k b : ℕ} {a i : I}

def Job.together (y : Job F) (lag : Grid ℤ) : Delayed.Task F :=
  ((y.count,y.width,tab (((fun _ => false),0,0),fun _ => 0) y.count
    (fun k => (y.actions k,lag k)),tab (fun _ => 0) y.count (fun k => (y.flags k).2.1)),y.arg.2)

structure Runs (x : Job F) (e : I ≃ Fin x.width) (y : Job F) (g : I ≃ Fin y.width)
    (cut len : ℕ → ℕ) (lag : Grid ℤ) : Prop where
  base : y.2 = x.2
  axes : ∀ i, (g i).val = (e i).val
  zero : cut 0 = 0
  last : cut y.count = x.count
  next : ∀ k < y.count, cut (k+1) = cut k + (len k + 1)
  old : ∀ k < y.count, ∃ j,
    PackedOld (x.archive e) (cut k) (len k) j (y.archive g) k
  area : ∀ k < y.count, (y.flags k).2.2.2.2 = (x.flags (cut k+len k)).2.2.2.2
  bid : ∀ k < y.count, (y.flags k).2.1 = x.bids (cut k)
  start : ∀ k < y.count, (y.flags k).2.2.1 = (x.flags (cut k)).2.2.1
  length : ∀ k < y.count, (y.flags k).2.2.2.1 =
    (x.session e).elapsed (cut k) (len k+1)
  delay : ∀ k < y.count, ∀ i, lag k (e i).val =
    (x.session e).delay (cut k) (len k+1) i
  flips : ∀ k < y.count, ∀ i, x.changed (e i).val = true → ∀ l ≤ len k,
    (x.archive e).zone (cut k+l) i ↔ (x.archive e).zone (cut k) i

theorem Prepared.line (d : Prepared x e r α π p s P₀ A₀ A Z W) (v : o < x.count) :
    (x.archive e).LineAt {i | i ∈ Z} (forestForm A A₀) o :=
  (d.measured.lineAt (FitsInside.surface d.tape.clean.built d.cross)
    (fun z => ⟨z,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _)
    (x.archive e).first).1 o (Nat.zero_le o) (by rw [zero_add,← d.length];exact v)

theorem Prepared.point (d : Prepared x e r α π p s P₀ A₀ A Z W) (v : o < x.count) :
    ∃ j a, Point (x.archive e) (x.session e) {i | i ∈ Z} s o j a :=
  d.measured.point (Nat.zero_le o) (by rw [zero_add,← d.length];exact v) (fun _ _ => rfl)

/-! The compressed input has a postordered laminar family of masks. The last member of a run supplies its whole mask. -/
namespace Runs
variable (h : Runs x e y g cut len lag)

section

include h

theorem width : y.width = x.width := by
  simpa using Fintype.card_congr (g.symm.trans e)

theorem top (w : k < y.count) : cut k + len k < x.count := by
  obtain ⟨_,p⟩ := h.old _ w
  exact p.old _ le_rfl

theorem entry (w : k < y.count) : cut k < x.count :=
  (Nat.le_add_right _ _).trans_lt (h.top w)

theorem zone (w : k < y.count) (i : I) :
    (y.archive g).zone k i ↔ (x.archive e).zone (cut k+len k) i := by
  change (y.flags k).2.2.2.2 (g i).val = true ↔ _
  rw [h.area k w,h.axes]
  rfl

theorem order (v : j ≤ k) (w : k < y.count) : cut j+len j ≤ cut k+len k := by
  induction k,v using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    rw [h.next k (by omega)]
    have := ih (by omega)
    omega

theorem masks (d : Prepared x e r α π p s P₀ A₀ A Z W) : y.shape.Sound := by
  have b := d.tape.taped.span
  rw [zero_add,← d.length] at b
  apply sound (e:=g) (L:=α.zone)
  constructor
  · intro o _ t i w
    exact b.inside _ (Nat.zero_le _) (h.top t) _ ((h.zone t i).mp w)
  · intro o _ t
    obtain ⟨i,v,w⟩ := b.active _ (Nat.zero_le _) (h.top t)
    obtain ⟨j,c⟩ := h.old _ t
    have u := (c.pin _ le_rfl).symm.trans v
    have r : j = i := e.injective (Fin.ext u)
    subst i
    exact ⟨j,c.pinKey,(h.zone t _).mpr w⟩
  intro i j _ a w
  rcases b.nested _ _ (Nat.zero_le _) (h.order a w) (h.top w) with p|p
  · exact .inl (fun l v => (h.zone w _).mpr (p _ ((h.zone (a.trans_lt w) l).mp v)))
  exact .inr (fun l v d => p _ ((h.zone (a.trans_lt w) l).mp v) ((h.zone w _).mp d))

theorem readable (v : Readable x e π Δ K) : Readable y g π Δ K := by
  constructor
  · intro i
    rw [Job.price,h.base,h.axes];exact v.prices i
  · intro i
    rw [Job.changed,h.base,h.axes];exact v.flip i
  intro i m j
  rw [Job.rows,h.base,h.axes,h.axes];exact v.entries i m j

end

/-! The compressed prefix products give the old column at the last position of every run. Kernel answers on the two physical forests can differ by a common scale. -/
section

include h

theorem pastMap (v : k ≤ y.count) :
    (y.archive g).product k = (x.archive e).product (cut k) := by
  induction k with
  | zero => rw [h.zero];rfl
  | succ k ih =>
    obtain ⟨_,p⟩ := h.old _ v
    rw [h.next k v]
    exact p.advance (ih (by omega))

theorem past (w : k < y.count) (i : I) :
    (y.archive g).past k i = (x.archive e).past (cut k+len k) i := by
  obtain ⟨_,p⟩ := h.old _ w
  have r := p.answer (h.pastMap w.le)
  change (y.archive g).answer.2.2 k (g i).val = (x.archive e).answer.2.2 _ (e i).val
  rw [r,h.axes]

theorem upper (d : Prepared x e r α π p s P₀ A₀ A Z W) (w : k < y.count) :
    Proportional ((y.session g).input k) ((x.session e).input (cut k+len k)) :=
  (d.line (h.top w)).compare (d.readable.feed d.masks)
    ((h.readable d.readable).feed (h.masks d)) (h.top w) w (h.zone w) (h.past w)

theorem data (d : Prepared x e r α π p s P₀ A₀ A Z W) (w : k < y.count) :
    ∃ c : F, c ≠ 0 ∧ Delayed.data (y.together lag) k =
      c • Adaptive.data (x.session e).arg (cut k+len k) := by
  obtain ⟨c,n,b⟩ := (h.upper d w).factor
  refine ⟨c,n,?_⟩
  funext j
  by_cases r : j < x.width
  · obtain ⟨i,f⟩ := e.surjective ⟨j,r⟩
    have q := (h.axes i).trans (show (e i).val = j from congrArg Fin.val f)
    have l := b i
    change Adaptive.data y.arg k (g i).val =
      c * Adaptive.data x.arg (cut k+len k) (e i).val at l
    rw [q,← h.axes i,q] at l
    exact l
  have t : ¬ j < y.width := h.width.symm ▸ r
  change rectangle y.count y.width y.vectors k j =
    c * rectangle x.count x.width x.vectors (cut k+len k) j
  simp [rectangle,tab,w,h.top w,r,t]

end

/-! All flips within a run occur on the same axes. Thus one subtraction of the original price sum gives the exact target for its entry. -/
section

include h

theorem spent (d : Prepared x e r α π p s P₀ A₀ A Z W) (w : k < y.count) :
    y.spent k = x.spent (cut k) := by
  obtain ⟨X,_,_,n,m,_⟩ := d.line (h.top w)
  have z : Exactly {i | i ∈ Z} {i | (x.archive e).zone (cut k) i} X := by
    intro i
    rw [m i]
    exact and_congr_left (fun v => h.flips _ w i ((d.readable.flip i).mpr v) _ le_rfl)
  exact ((h.readable d.readable).sum n (o:=k)
    (fun i => (m i).trans (and_congr_left' (h.zone w i).symm))).trans
    (d.readable.sum n z).symm

theorem schedule (d : Prepared x e r α π p s P₀ A₀ A Z W) (w : k < y.count) :
    Timetable (x.session e) (cut k) (len k) ((y.together lag).1.2.2.1 k) := by
  have u : (y.together lag).1.2.2.1 k = (y.actions k,lag k) :=
    by simp only [Job.together,tab_in _ _ w]
  have v (x : Job F) (o : ℕ) (m : o < x.count) :
      x.actions o = ((x.flags o).2.2.2.2,(x.flags o).2.2.1 - x.spent o,
        (x.flags o).2.2.2.1) := tab_in _ _ m
  rw [u]
  constructor
  · change (y.actions k).1 = (x.actions (cut k+len k)).1
    rw [v _ _ w,v _ _ (h.top w)]
    exact h.area _ w
  · change (y.actions k).2.1 = (x.actions (cut k)).2.1
    rw [v _ _ w,v _ _ (h.entry w),h.start k w,h.spent d w]
  · change (y.actions k).2.2 = _
    rw [v _ _ w]
    exact h.length _ w
  · exact h.delay _ w

theorem initial : (y.together lag).2.1 = (x.session e).arg.2.1 := by
  change (y.signed,fun _ => false) = (x.signed,fun _ => false)
  rw [Job.signed,Job.signed,h.width,Job.changed,Job.price,h.base]

end

end Runs

/-! When same-side child pins are reused, the exact side balance forces the new address to stay fixed on the old run. -/
section

def Reuses (x : Job F) (e : I ≃ Fin x.width) (s : I → ℤ) (Z : List I)
    (m : ℕ) (cut len : ℕ → ℕ) :=
  ∀ k < m, ∀ l ≤ len k, ∀ a b,
    (x.session e).address (cut k) = (e a).val →
    (x.session e).address (cut k+l) = (e b).val →
    onSide {i | i ∈ Z} s a = onSide {i | i ∈ Z} s b → a = b

namespace Runs
variable (h : Runs x e y g cut len lag)
include h

theorem increasing (d : Prepared x e r α π p s P₀ A₀ A Z W)
    (w : k < y.count) (t : j < len k) (i : I)
    (f : (x.session e).group (cut k+j) i) :
    (x.session e).group (cut k+(j+1)) i := by
  obtain ⟨a,u⟩ := h.old _ w
  obtain ⟨b,_,v⟩ := d.point (u.old _ t.le)
  obtain ⟨c,_,l⟩ := d.point (u.old _ t)
  have m : b = a := e.injective (Fin.ext (v.pivot.symm.trans (u.pin _ t.le)))
  have n : c = a := e.injective (Fin.ext (l.pivot.symm.trans (u.pin _ t)))
  subst b c
  have z := d.tape.taped.span
  rw [zero_add,← d.length] at z
  have t₀ := z.nested (cut k+j) _ (Nat.zero_le _) (by omega : cut k+j ≤ cut k+(j+1))
    (u.old _ t)
  exact (l.area i).mp ((t₀.resolve_right (fun p => p _ v.held l.held)) i ((v.area i).mpr f))

theorem steady (d : Prepared x e r α π p s P₀ A₀ A Z W)
    (m : Reuses x e s Z y.count cut len) (w : k < y.count) :
    ∃ a, Steady (x.session e) (cut k) (len k) a := by
  obtain ⟨_,a,v⟩ := d.point (h.entry w)
  obtain ⟨j,u⟩ := h.old _ w
  refine ⟨a,?_,fun _ t i => h.increasing d w t i⟩
  intro l t
  obtain ⟨_,b,q⟩ := d.point (u.old l t)
  have r := u.pin 0 (Nat.zero_le _)
  rw [Nat.add_zero] at r
  have y := q.same v ((u.pin l t).trans r.symm)
    (fun i b => h.flips k w i ((d.readable.flip i).mpr b) l t)
  have c := m k w l t a b v.selected q.selected y.symm
  exact c.symm ▸ q.toSignal

end Runs

end

/-! Entire compressed postorder pass. The logical original program is used to state the refinement of the returned data. -/
section

abbrev Pass (F : Type) := Job F × Grid ℤ
abbrev Receipt (F : Type) := Delayed.Log F × Mem ℤ

def Job.emptyReceipt (x : Job F) : Receipt F :=
  (((fun _ => (0,fun _ => 0)), fun _ _ => (0,0)),x.signed)

def Job.collect (x : Job F) (lag : Grid ℤ) : Receipt F :=
  if x.count = 0 then x.emptyReceipt else
    (Delayed.written (x.together lag),(Delayed.solve (x.together lag)).2.1)

namespace Runs
variable (h : Runs x e y g cut len lag)
  (d : Prepared x e r α π p s P₀ A₀ A Z W)
  (m : Reuses x e s Z y.count cut len)
include h d m

theorem partitioned : Partitioned (x.session e) (y.together lag) cut len :=
  ⟨h.width,h.initial,h.zero,h.last,h.next,
    fun _ w => ⟨w,h.schedule d w,(tab_in (fun _ => 0) (fun k => (y.flags k).2.1) w).trans (h.bid _ w),h.data d w⟩,fun _ w => h.steady d m w⟩

theorem charge (i : I) :
    (y.collect lag).2 (e i).val = x.solve.2.1 (e i).val := by
  have u := (h.partitioned d m).terminal.price i
  have v := x.success.2
  rw [v]
  rw [Job.collect]
  split
  next f =>
    have q : (y.together lag).1.1 = 0 := f
    have a := (Delayed.success (y.together lag)).2
    rw [q] at a
    rw [a] at u
    exact u
  · exact u

theorem address (w : k < y.count) (u : j ≤ len k) :
    ((y.collect lag).1.1 k).1 = (x.session e).address (cut k+j) := by
  rw [Job.collect,ite_eq_right (by omega : y.count ≠ 0)]
  exact (h.partitioned d m).pinAt w u

theorem read (w : k < y.count) (u : j ≤ len k) (i a : I)
    (v : (x.session e).address (cut k+j) = (e a).val) :
    Delayed.query (y.collect lag).1 k (e i).val
      ((x.session e).timeAt (cut k) j) ((x.session e).timeAt (cut k) (j+1)) =
      (x.session e).vector (cut k+j) a i := by
  rw [Job.collect,ite_eq_right (by omega : y.count ≠ 0)]
  exact (h.partitioned d m).query w u i a v

end Runs

end

end NR53.Postorder
