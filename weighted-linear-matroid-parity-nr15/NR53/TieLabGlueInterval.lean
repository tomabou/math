import NR53.TieLabGlueSync

/-! An interval may begin at different archive offsets when all matched axes are fresh. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Glue
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open Refill Restitch Packing
variable {F : Type} [Field F] [DecidableEq F] {n m a b c d k l o j₀ : ℕ}
  {x y : Refill.File F} {κ κ' : Replace.Packet F}
  {R : Fin m → Fin n → Prop} {e : Fin m ↪ Fin n}
  {i j : Fin m} {u v : Fin n} {π : Fin n → ℤ}
  {r : ℕ → Fin m → ℕ} {s : ℕ → Fin n → ℕ}
  {L : Set (Fin n)}

section

structure Window (x y : Refill.File F) (R : Fin m → Fin n → Prop)
    (r : ℕ → Fin m → ℕ) (s : ℕ → Fin n → ℕ) (a b l : ℕ) : Prop where
  unique : Unique R
  source : Restitch.Ordering x m r
  target : Rank y n s
  limits : a+l ≤ x.count ∧ b+l ≤ y.count
  first : ∀ ⦃i j u v⦄, R i u → R j v → r 0 i < r 0 j → s 0 u < s 0 v
  base : ∀ i u, R i u → unused x i a ∧ unused y u b ∧ x.table.2 i.val = y.table.2 u.val
  steps : ∀ k < l, Step x y R (a+k) (b+k)

namespace Window
variable (w : Window x y R r s a b l)
include w

theorem initial : Sync x y R r s a b := by
  have e := (Nat.le_add_right _ _).trans w.limits.1
  have f := (Nat.le_add_right _ _).trans w.limits.2
  constructor
  · intro i u h
    obtain ⟨d,g,z⟩ := w.base _ _ h
    exact ⟨d.held.1.trans g.held.1.symm,iff_of_false d.held.2.1 g.held.2.1,
      d.held.2.2.trans (z.trans g.held.2.2.symm)⟩
  intro i j u v h t b
  obtain ⟨d,g,_⟩ := w.base _ _ h
  obtain ⟨p,q,_⟩ := w.base _ _ t
  refine g.early w.target q f (w.first h t ?_)
  rcases lt_trichotomy (r 0 i) (r 0 j) with y|y|y
  · exact y
  · exact False.elim (b.ne (congrArg (r a) (w.source.inj _ (Nat.zero_le _) y)))
  exact False.elim (b.not_ge (p.early (rank w.source) d e y).le)

theorem through (h : k ≤ l) : Sync x y R r s (a+k) (b+k) := by
  induction k with
  | zero => exact w.initial
  | succ k ih =>
    exact (w.steps k h).progress w.unique (rank w.source) w.target
      (ih (Nat.le_of_succ_le h))

end Window

end

/-! Transfer the exact pivot inequalities from a local execution to its image. -/
theorem Window.test (w : Window x y R r s a b l) (h : k < l) :
    tests y n s (b+k) := by
  have t := w.steps k h
  have z := w.through h.le
  obtain ⟨j,v,m,q,g⟩ := t.pivot
  intro v' p u d f e
  have eq : v' = v := Fin.ext (p.symm.trans g)
  subst v'
  obtain ⟨i,t₀⟩ := t.onto _ d
  obtain ⟨a₀,b₀,c₀⟩ := z.1 t₀
  obtain ⟨a₁,b₁,c₁⟩ := z.1 m
  have v₀ := w.source.best _ t.old _ q _ ((t.mask _ _ t₀).mpr d)
    (c₀.trans (f.trans c₁.symm)) (by rwa [t.vector _ _ t₀])
  rw [← a₀,← a₁,← b₀,← b₁]
  refine ⟨v₀.1,fun h => ⟨(v₀.2 h).1,fun d => ?_⟩⟩
  rcases ((v₀.2 h).2 d).eq_or_lt with eq|lt
  · exact (congrArg (s (b+k)) ((w.unique t₀ m).mp (w.source.inj _ t.old.le eq))).le
  exact (z.2 t₀ m lt).le

/-! Use the true mask history and the natural initial order of the physical coordinates. -/
def order (x : Refill.File F) (n : ℕ) :=
  Restitch.archived (orderTag n x.tape) (Function.Embedding.refl (Fin n))

theorem start (κ : Replace.Packet F) (e : Fin m ↪ Fin n) (i : Fin m) :
    Restitch.archived (orderTag n κ) e 0 i = (e i).val := by
  exact tab_in _ _ (e i).isLt

theorem natural (x : Refill.File F) (n : ℕ) (i : Fin n) : order x n 0 i = i.val :=
  start x.tape _ i

theorem standard (x : Refill.File F) (n : ℕ) :
    Crop.Slots (Function.Embedding.refl (Fin n)) (orderTag n x.tape) (Refill.tag x n) :=
  ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ h => h,fun _ _ _ => rfl⟩

theorem ordered (v : Played (orderTag n x.tape) L π)
    (cost : ∀ i ∈ L, x.table.2 i.val = π i) :
    Restitch.Ordering x n (order x n) :=
  v.ordering (standard x n) (fun i _ => ⟨i,rfl⟩) cost

theorem chart (w : Crop.Slots e (orderTag n κ) (Refill.tag x m))
    (h : ∀ k < κ.1, ∀ u, (orderTag n κ).zone k u → u ∈ Set.range e) :
    Restitch.Chart x (Retie.job n κ (fun _ => 0)) (Equiv.refl (Fin n)) e := by
  have p : x.count = κ.1 := w.length
  refine ⟨p,?_,?_⟩
  · intro k b v g
    change tab (fun _ => false) κ.1 (fun o => (κ.2.1.2 o).2.2.2.2) k v.val = true at g
    rw [tab_in _ _ (b.trans_eq p)] at g
    exact h k (b.trans_eq p) v g
  intro k b i
  change tab (fun _ => false) κ.1 (fun o => (κ.2.1.2 o).2.2.2.2) k (e i).val = true ↔ _
  rw [tab_in _ _ (b.trans_eq p)]
  exact (w.zone _ (b.trans_eq p) i).symm

/-! Every cropped chart inherits stable ranks from its enclosing masks. -/
theorem from_chart {D : Postorder.Job F} {g : Fin n ≃ Fin D.width}
    (c : Restitch.Chart x D g e) : Rank x m (slotsAt D g e) := by
  refine ⟨?_,?_,?_⟩
  · intro o _ i j h
    exact e.injective (g.injective ((Heavy.order D.width D.rankInput.2 o).inj h))
  · intro o v i j h t
    exact Heavy.prior (Heavy.order D.width D.rankInput.2 o) (q:=D.rankInput.2 o)
      (g (e i)).isLt (g (e j)).isLt
      (Bool.eq_iff_iff.mpr ((c.late v i).trans (h.trans (c.late v j).symm))) t
  intro o v i j h t
  exact Heavy.behind (Heavy.order D.width D.rankInput.2 o) (q:=D.rankInput.2 o)
    (g (e i)).isLt (g (e j)).isLt
    (Bool.eq_false_iff.mpr (mt (c.late v i).mp h)) ((c.late v j).mpr t)

theorem inherited (w : Crop.Slots e (orderTag n κ) (Refill.tag x m))
    (h : ∀ k < κ.1, ∀ u, (orderTag n κ).zone k u → u ∈ Set.range e) :
    Rank x m (Restitch.archived (orderTag n κ) e) :=
  from_chart (chart w h)

theorem default_rank (x : Refill.File F) (n : ℕ) : Rank x n (order x n) :=
  inherited (standard x n) (fun _ _ i _ => ⟨i,rfl⟩)

/-! The stored archive confines each pivot and every active coordinate to its own component. -/
structure Covered (x : Refill.File F) (n a l : ℕ) (L : Set (Fin n)) : Prop where
  room : a+l ≤ x.count
  inside : ∀ k < l, ∀ i, Selected x n (a+k) i → i ∈ L
  pivot : ∀ k < l, ∃ i ∈ L, (x.flags (a+k)).1 = i.val

theorem covered [NeZero n] {α : Spin.Structure (Fin n)}
    {P Q : Fin n → ℤ} {Z : FamilyOut F (Fin n)}
    {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {b₀ : Bool}
    (t : Kept (orderTag n x.tape).Known b₀ a α π P Q Z A)
    (z : a+α.nodes ≤ x.count) : Covered x n a α.nodes α.zone := by
  refine ⟨z,fun k h _ v => restricted t (Nat.le_add_right _ k) (Nat.add_lt_add_left h a) v,?_⟩
  intro k h
  obtain ⟨i,u,p,_⟩ := t.taped.colors (Nat.le_add_right _ k) (Nat.add_lt_add_left h a)
  exact ⟨i,u,p⟩

theorem Covered.all (t : Covered x n 0 x.count L) {k : ℕ} (h : k < x.count) :
    ∀ i, Selected x n k i → i ∈ L := by
  simpa only [Nat.zero_add] using t.inside k h

/-! A cropped table inherits the flag, pivot and vector of each active record. -/
def back (e : Fin m ↪ Fin n) (L : Set (Fin n)) (u : Fin n) (i : Fin m) :=
  u = e i ∧ u ∈ L

theorem back_unique (e : Fin m ↪ Fin n) (L : Set (Fin n)) : Unique (back e L) := by
  rintro _ _ i j ⟨rfl,_⟩ ⟨rfl,_⟩
  exact e.injective.eq_iff

theorem project_step (h : Covered x n 0 x.count L)
    (g : Crop.Slots e (orderTag n x.tape) (Refill.tag y m)) (sub : L ⊆ Set.range e)
    (p : k < x.count) :
    Step x y (back e L) k k := by
  have b : y.count = x.count := g.length
  have z : k < y.count := p.trans_eq b.symm
  refine ⟨p,z,?_,?_,?_,?_,(g.time _ p).symm,?_⟩
  · intro u d
    have q := h.all p u d
    obtain ⟨i,r⟩ := sub q
    exact ⟨i,r.symm,q⟩
  · intro i d
    exact ⟨e i,rfl,h.all p _ ((g.zone _ p i).mp d)⟩
  · rintro _ i ⟨rfl,_⟩
    exact (g.zone _ p i).symm
  · obtain ⟨u,q,t⟩ := h.pivot _ p
    rw [Nat.zero_add] at t
    obtain ⟨i,rfl⟩ := sub q
    exact ⟨e i,i,⟨rfl,q⟩,t,g.pin _ p i t⟩
  rintro _ i ⟨rfl,_⟩
  exact (rectangle_in x.vectors p (e i).isLt).symm.trans
    ((g.row _ p i).symm.trans (rectangle_in y.vectors z i.isLt))

/-! The restricted serial numbering follows the original ranks even when columns are renumbered. -/
theorem project (u : Restitch.Ordering x n (order x n)) (h : Covered x n 0 x.count L)
    (g : Crop.Slots e (orderTag n x.tape) (Refill.tag y m)) (sub : L ⊆ Set.range e)
    (f : ∀ i, e i ∈ L → y.table.2 i.val = x.table.2 (e i).val) :
    Restitch.Ordering y m (Restitch.archived (orderTag n x.tape) e) := by
  have t := inherited g (fun _ b j v => sub (h.all b j v))
  have q : y.count = x.count := g.length
  have z : Window x y (back e L) (order x n) (Restitch.archived (orderTag n x.tape) e)
      0 0 x.count := by
    refine ⟨back_unique e L,u,t,⟨(Nat.zero_add _).le,by rw [Nat.zero_add,q]⟩,?_,?_,?_⟩
    · rintro _ _ i j ⟨rfl,_⟩ ⟨rfl,_⟩
      rw [natural,natural,start,start]
      exact id
    · rintro _ i ⟨rfl,v⟩
      exact ⟨fun _ b => (Nat.not_lt_zero _ b).elim,fun _ b => (Nat.not_lt_zero _ b).elim,
        (f i v).symm⟩
    intro k l
    rw [Nat.zero_add]
    exact project_step h g sub l
  apply t.finish
  intro k l
  simpa only [Nat.zero_add] using z.test (l.trans_eq q)

/-! The rank test on an unchanged component is independent of its starting offset. -/
theorem copy_step (h : Covered x n a l L)
    (g : Copies n x.tape a y.tape b l) (p : k < l) :
    Step x y (back (Function.Embedding.refl (Fin n)) L) (a+k) (b+k) := by
  have t := g k p
  have j : a+k < x.count := (Nat.add_lt_add_left p a).trans_le h.room
  have f : b+k < y.count := t.bound
  refine ⟨j,f,?_,?_,?_,?_,t.time.symm,?_⟩
  · exact fun i z => ⟨i,rfl,h.inside k p i z⟩
  · exact fun i z => ⟨i,rfl,h.inside k p i ((t.area i).mp z)⟩
  · intro i j q
    have l : i = j := q.1
    subst j
    exact (t.area i).symm
  · obtain ⟨i,u,z⟩ := h.pivot k p
    exact ⟨i,i,⟨rfl,u⟩,z,t.pin.trans z⟩
  intro i u q
  have l : i = u := q.1
  subst u
  exact (rectangle_in x.vectors j i.isLt).symm.trans
    ((congrFun t.row i).symm.trans (rectangle_in y.vectors f i.isLt))

theorem copied (h : Covered x n a l L)
    (g : Copies n x.tape a y.tape b l) (d : b+l ≤ y.count)
    (u : Restitch.Ordering x n (order x n))
    (v : ∀ i ∈ L, unused x i a ∧ unused y i b ∧ x.table.2 i.val = y.table.2 i.val)
    (p : k < l) :
    tests y n (order y n) (b+k) := by
  have t : Window x y (back (Function.Embedding.refl (Fin n)) L)
      (order x n) (order y n) a b l := by
    refine ⟨back_unique _ _,u,default_rank _ _,⟨h.room,d⟩,?_,?_,fun _ h' => copy_step h g h'⟩
    · rintro _ _ i j ⟨rfl,_⟩ ⟨rfl,_⟩
      rw [natural,natural,natural,natural]
      exact id
    intro i u q
    have z : i = u := q.1
    subst u
    exact v i q.2
  exact t.test p

/-! A local rank test remains valid after insertion at its original ordered coordinates. -/
theorem pushed_step (g : Crop.Back.Inserted e (Refill.tag y n) (Refill.tag x m) b)
    (j : k < x.count) (q : (x.flags k).1 < m) :
    Step x y (fun i u => e i = u) k (b+k) := by
  have f : b+k < y.count := (Nat.add_lt_add_left j b).trans_le g.size
  let a : Fin m := ⟨_,q⟩
  refine ⟨j,f,fun i _ => ⟨e i,rfl⟩,fun i h => g.internal k j i h,?_,
    ⟨a,e a,rfl,rfl,g.pin _ j a rfl⟩,(g.time k j).symm,?_⟩
  · rintro i _ rfl
    exact (g.area _ j i).symm
  rintro i _ rfl
  have z := congrFun (g.row k j) (e i)
  rw [Crop.Back.on_image] at z
  exact (rectangle_in x.vectors j i.isLt).symm.trans
    (z.symm.trans (rectangle_in y.vectors f (e i).isLt))

theorem pushed (g : Crop.Back.Inserted e (Refill.tag y n) (Refill.tag x m) b)
    (q : ∀ o < x.count, (x.flags o).1 < m) (order₀ : StrictMono e)
    (u : Restitch.Ordering x m (order x m))
    (v : ∀ i, unused y (e i) b ∧ x.table.2 i.val = y.table.2 (e i).val)
    (j : k < x.count) : tests y n (order y n) (b+k) := by
  have t : Window x y (fun i w => e i = w) (order x m) (order y n) 0 b x.count := by
    refine ⟨?_,u,default_rank _ _,⟨(Nat.zero_add _).le,g.size⟩,?_,?_,?_⟩
    · rintro i j _ _ rfl rfl
      exact e.injective.eq_iff.symm
    · rintro i j _ _ rfl rfl
      rw [natural,natural,natural,natural]
      exact fun h => order₀ (show i < j from h)
    · rintro i _ rfl
      exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,v i⟩
    intro k d
    rw [Nat.zero_add]
    exact pushed_step g d (q k d)
  exact t.test j

/-! The enumeration loop appends in strictly increasing physical order. -/
def RowFirst (n : ℕ) (lit : Mem Bool) :=
  ∀ i < n, ∀ j < n, lit i = true → lit j ≠ true → i < j

theorem ordered_ids (f : Mem Bool) (n : ℕ) :
    ∀ i j, i < j → j < (enumerate f n).1 → (enumerate f n).2 i < (enumerate f n).2 j := by
  induction n with
  | zero =>
    intro i j _ h
    exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro i j l
    change j < (if f n then pushId n (enumerate f n) else enumerate f n).1 → _
    cases q : f n
    · have z : enumerate f (n+1) = enumerate f n := by
        simp only [enumerate,scan,q,Bool.false_eq_true,ite_false]
      rw [z]
      exact ih i j l
    have z : enumerate f (n+1) = pushId n (enumerate f n) := by
      simp only [enumerate,scan,q,ite_true]
    rw [z]
    change j < (enumerate f n).1+1 → _
    intro h
    have b := Nat.le_of_lt_succ h
    rw [pushId]
    simp only [store_other _ _ (l.trans_le b).ne]
    rcases b.eq_or_lt with a|a
    · have w := ((enumerate_spec f n).valid i (l.trans_le b)).1
      rw [a,store_same]
      exact w
    rw [store_other _ _ a.ne]
    exact ih i j l a

/-! The row-first local addresses also preserve order in the ordinary row-first board. -/
section
open Restart

theorem ordered_concat {lit w : Mem Bool} (u : RowFirst n lit)
    (i j : ℕ) (l : i < j) (d : j < (joint (divide w lit n)).1) :
    (joint (divide w lit n)).2 i < (joint (divide w lit n)).2 j := by
  let a := enumerate (fun k => w k && lit k) n
  let b := enumerate (fun k => w k && !lit k) n
  change j < a.1+b.1 at d
  change (concat a b).2 i < (concat a b).2 j
  rw [concat_at _ _ (l.trans d),concat_at _ _ d]
  by_cases t : j < a.1
  · rw [ite_eq_left t,ite_eq_left (l.trans t)]
    exact ordered_ids _ n _ _ l t
  rw [ite_eq_right t]
  have h : j-a.1 < b.1 := by omega
  by_cases s : i < a.1
  · rw [ite_eq_left s]
    have g := (enumerate_spec (fun k => w k && lit k) n).valid i s
    have q := (enumerate_spec (fun k => w k && !lit k) n).valid _ h
    exact u _ g.1 _ q.1 ((Bool.and_eq_true _ _).mp g.2).2
      (by have y := ((Bool.and_eq_true _ _).mp q.2).2;simpa using y)
  rw [ite_eq_right s]
  exact ordered_ids _ n _ _ (by omega : i-a.1 < j-a.1) h

theorem ranked_order {w lit : Mem Bool} (u : RowFirst n lit) (k : ℕ) (h : k = n)
    (t : Forest.Ranked (roster k w lit) w lit e) : StrictMono e := by
  subst k
  intro i j l
  change (e i).val < (e j).val
  rw [← t.index.forward i,← t.index.forward j]
  exact ordered_concat (w:=w) u _ _ l (j.isLt.trans_eq t.size.symm)

end

/-! Locate each output record inside the corresponding old nonempty top component. -/
section
variable {f : ℕ → ℕ} {α : Spin.Structure (Fin n)}

theorem root_at_image (p : f a ≤ o) (q : o < f (a+α.nodes)) :
    ∃ γ b, Forest.Root α a γ b ∧ 0 < γ.nodes ∧ f b ≤ o ∧ o < f (b+γ.nodes) := by
  induction α generalizing a with
  | void | pair => simp only [Spin.Structure.nodes,Nat.add_zero] at q;omega
  | stretchBy => exact ⟨_,_,.stem,Nat.succ_pos _,p,q⟩
  | merge α β l r =>
    rw [Spin.Structure.nodes,← Nat.add_assoc] at q
    by_cases t : o < f (a+α.nodes)
    · obtain ⟨γ,b,u,g,z⟩ := l p t
      exact ⟨γ,b,.left u,g,z⟩
    obtain ⟨γ,b,u,g,z⟩ := r (le_of_not_gt t) q
    exact ⟨γ,b,.right u,g,z⟩

theorem root_number {b : ℕ} {γ : Spin.Structure (Fin n)}
    (p : f b ≤ o) (q : o < f (b+γ.nodes)) :
    ∃ k < offsetSize f b γ, o = f b + k := by
  exact ⟨o-f b,by unfold offsetSize;omega,by omega⟩

end

end NR53.Branched.Rescan.Renew.Glue
