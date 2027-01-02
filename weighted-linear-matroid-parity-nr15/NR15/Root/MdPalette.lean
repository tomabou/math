import NR53.WideLabDocketRepair
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
open Finset Matrix Skew Postorder.Split Contacts.Remap.Runs
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n m k b t j o q i : ℕ} {p r : Mem Bool} {X Y : Type} {ι : Type*} {T U : ι → ℝ} {w : Ids}
  {f : Mem ℕ} {g : Mem Bool} {d : Table}
local notation "pt" => Postorder.Split.cut
variable {z : Sheet}
variable {a₀ : Raw}
open Agenda Pack
open Replace.Adaptive
variable {s : Script} {x y : Grid F}
variable {a : Raw} {F₀ : Mem (ℤ × ℤ)} {prices : Mem ℤ}
  {τ : Mem ℤ} {χ : Fin m → ℤ} {g₀ : Mem ℤ}
  {μ : Strip} {u : Mem ℕ} {δ : ℝ}

open Postorder.Split.Pages
variable {l : ℕ} {strip : Strip}

structure Layers (x : Strip) (n : ℕ) (r : Mem Bool) : Prop where
  last : Stops x.count x.endBit
  eqKey : ∀ k, k+1 < x.count → x.endBit k = false → x.key k = x.key (k+1)
  grow : ∀ k, k+1 < x.count → x.endBit k = false →
    ∀ i < n, x.mask k i = true → x.mask (k+1) i = true
  row : ∀ k, k+1 < x.count → x.endBit k = false →
    ∀ i < n, r i = true → x.mask (k+1) i = true → x.mask k i = true
  active : ∀ k, k+1 < x.count → x.endBit k = false → ∃ i < n, r i = true ∧ x.mask k i = true
  nest : ∀ k l, k ≤ l → l < x.count → ∀ i < n, x.mask k i = true →
    x.mask l i = true → ∀ j < n, x.mask k j = true → x.mask l j = true
  valid : ∀ i, i < x.watch.1 → x.watch.2 i < n

section
namespace Layers
variable {x : Strip} (v : Layers x n r)

include v

theorem separated (i : ℕ) (t : i < n)
    (a : k+1 < x.count) (b : l+1 < x.count)
    (d : x.endBit k = false) (e : x.endBit l = false)
    (u : x.mask k i = false ∧ x.mask (k+1) i = true)
    (w : x.mask l i = false ∧ x.mask (l+1) i = true) :
    k ≤ l := by
  by_contra! h
  obtain ⟨j,m₀,m,y⟩ := v.active l b e
  have z := v.grow _ b e j m₀ y
  have f := v.nest (l+1) (k+1) (by omega) a i t w.2 u.2 j m₀ z
  have g := v.row k a d j m₀ m f
  have s := v.nest _ _ h (by omega) j m₀ z g i t w.2
  exact Bool.false_ne_true (u.1.symm.trans s)

theorem new_mark (a : k < x.count) (d : x.endBit k = false)
    (w : x.boundary k = true) :
    k+1 < x.count ∧ ∃ i < x.watch.1, x.entry k i = false ∧ x.entry (k+1) i = true := by
  have b : k+1 < x.count := by
    by_contra! h
    exact Bool.false_ne_true (d.symm.trans (v.last k (by omega)))
  refine ⟨b,?_⟩
  by_contra! g
  rw [(x.inside a).mpr ⟨d,?_⟩] at w
  · exact Bool.false_ne_true w
  intro i
  apply Bool.eq_iff_iff.mpr
  exact ⟨v.grow k b d _ (v.valid _ i.isLt),fun m =>
    by_contradiction (fun y => g _ i.isLt (Bool.eq_false_iff.mpr y) m)⟩

theorem card : x.table.1 ≤ (marks x.count x.endBit).card + x.watch.1 := by
  rw [Strip.table,parts_count]
  let A := marks x.count x.boundary \ marks x.count x.endBit
  have hit (k) (y : k ∈ A) := by
    obtain ⟨b,d⟩ := mem_sdiff.mp y
    obtain ⟨b,e⟩ := mem_filter.mp b
    exact show x.endBit k = false ∧ k+1 < x.count ∧
      ∃ i < x.watch.1, x.entry k i = false ∧ x.entry (k+1) i = true from
      have f : x.endBit k = false := Bool.eq_false_iff.mpr (fun r => d (mem_filter.mpr ⟨b,r⟩))
      ⟨f,v.new_mark (mem_range.mp b) f e⟩
  have u (a : ↥A) := (hit a a.property).2.2
  choose i e z using u
  have s : Function.Injective (fun a => (⟨i a,e a⟩ : Fin x.watch.1)) := by
    intro a b r
    have h : i a = i b := congrArg Fin.val r
    have g := z a
    rw [h] at g
    obtain ⟨d,t,_⟩ := hit a a.property
    obtain ⟨f,k,_⟩ := hit b b.property
    exact Subtype.ext (le_antisymm
      (v.separated _ (v.valid _ (e b)) t k d f g (z b))
      (v.separated _ (v.valid _ (e b)) k t f d (z b) g))
  have c : A.card ≤ x.watch.1 := by simpa using Fintype.card_le_of_injective _ s
  have y : marks x.count x.boundary ⊆ marks x.count x.endBit ∪ A := by
    intro k m
    exact mem_union.mpr (or_iff_not_imp_left.mpr (fun t => mem_sdiff.mpr ⟨m,t⟩))
  exact (card_le_card y).trans ((card_union_le _ _).trans (Nat.add_le_add_left c _))

end Layers
end

section
variable {x : Strip}
theorem Layers.ranges (v : Layers x n r) : Pieces x n 0 x.table := by
  have w : Stops x.count x.boundary := by
    intro k a
    rw [Strip.boundary,tab_in _ _ (show k < x.count by omega),Strip.finish,v.last k a,
      Bool.true_or]
  have b : Blocks x.count x.key x.table :=
    blocks w (fun k h u => v.eqKey k h (((x.inside (by omega)).mp u).1))
  have s (k) (h : k < x.table.1) (i) (a : pt x.table k ≤ i) (u : i < tip x.table k) :
      x.endBit i = false :=
    ((x.inside (u.trans (b.room h))).mp (within h a u)).1
  refine ⟨b,s,?_,?_,?_⟩
  · intro k h o a m i l
    exact along (v:=fun t => x.entry t i) h a m le_rfl
      (fun _ q e => ((x.inside (by omega)).mp e).2 ⟨_,l⟩)
  · intro k h o p a z y i l f
    induction p,z using Nat.le_induction with
    | base => exact f
    | succ p z ih =>
      exact v.grow _ (y.trans_lt (b.room h)) (s k h _ (a.trans z) y) _ l
        (ih (by omega))
  intro k h o a z i l;omega
end

theorem Layers.ends {α : Strip} (f : Layers α n r) : Stops α.count α.boundary := by
  intro k a
  rw [Strip.boundary,tab_in _ _ (show k < α.count by omega),Strip.finish,f.last k a,
    Bool.true_or]

structure Fusion (a₀ : Raw) (n : ℕ) (r p : Mem Bool) : Prop where
  route : Routing a₀.route a₀.upper a₀.lower
  high : Layers a₀.upper a₀.span r
  low : Layers a₀.lower n p
  old : ∀ i < a₀.span, a₀.old i < n

theorem Fusion.sorted (w : Fusion a₀ n r p) : Sorted a₀ a₀.plan := by
  have y := emptyKey w.route.stops
  refine ⟨y,?_⟩
  intro q h o j c b f i e g
  have z : pt a₀.plan q + len a₀.plan q = tip a₀.plan q := Agenda.position y h
  let l := o - pt a₀.plan q
  let u := j - pt a₀.plan q
  have a : l ≤ u := Nat.sub_le_sub_right b _
  have m : u ≤ len a₀.plan q := by unfold u;omega
  obtain ⟨μ,d,k,v⟩ := w.route.mapped (Layers.ends w.high) (Layers.ends w.low) h
  have t : u ≤ len μ.table k := m.trans_eq v.size
  have v₀ := v.inverse l (a.trans t)
  have v₁ := v.inverse u t
  rw [show pt (combined a₀.route a₀.upper a₀.lower) q + l = o from Nat.add_sub_of_le c] at v₀
  rw [show pt (combined a₀.route a₀.upper a₀.lower) q + u = j from Nat.add_sub_of_le (c.trans b)] at v₁

  rcases v.original with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [Nat.zero_add] at v₀ v₁
    have f := w.high.ranges
    have s := (Nat.add_le_add_left t _).trans_eq (Agenda.position (emptyKey (Layers.ends w.high)) v.valid)
    have z := s.trans_lt (f.blocks.room v.valid)
    rw [read_high w.route v₀ ((Nat.add_le_add_left a _).trans_lt z)] at g
    rw [read_high w.route v₁ z]
    exact f.grow _ v.valid _ _ (Nat.le_add_right _ _) (Nat.add_le_add_left a _) s i e g
  rw [read_low w.route v₀] at g
  rw [read_low w.route v₁]
  have f := w.low.ranges
  have s := (Nat.add_le_add_left t _).trans_eq (Agenda.position (emptyKey (Layers.ends w.low)) v.valid)
  exact f.grow _ v.valid _ _ (Nat.le_add_right _ _) (Nat.add_le_add_left a _) s _ (w.old i e) g
theorem Fusion.next (v : Fusion a n r p) (h : k < a.plan.1)
    (q : pt a.plan k ≤ o) (j : o < tip a.plan k) :
    (∃ t, t+1 < a.upper.count ∧ a.upper.boundary t = false ∧
      a.route.origin o = t ∧ a.route.origin (o+1) = t+1) ∨
    (∃ t, t+1 < a.lower.count ∧ a.lower.boundary t = false ∧
      a.route.origin o = a.upper.count+t ∧ a.route.origin (o+1) = a.upper.count+(t+1)) := by
  have y : o < a.route.total := j.trans (v.sorted.blocks.room h)
  have b : edgeBit a.route a.upper a.lower o = false := Pack.within h q j
  rw [edgeBit,tab_in _ _ y] at b
  obtain ⟨i,g⟩ := v.route.fromAt o y
  have m := v.route.next _ i b
  have z := (v.route.toAt _ m.1).2
  rw [m.2,g] at z
  rw [v.route.length] at i
  rw [priorBit] at b
  split at b
  next e =>
    have f := Layers.ends v.high
    exact .inl ⟨_,lt_of_le_of_ne e (fun r => Bool.false_ne_true (b.symm.trans (f _ r))),b,rfl,z⟩
  next e =>
    have f := Layers.ends v.low
    refine .inr ⟨_,lt_of_le_of_ne (by omega) (fun r => Bool.false_ne_true (b.symm.trans (f _ r))),
      b,?_,?_⟩ <;> omega

theorem Fusion.read (v₀ : Fusion a n r p) (d : o < a.count)
    (h : i < a.span) :
    masks (sheet a a.plan) o i = a.bit o i := by
  obtain ⟨k,t,f,h₀⟩ := v₀.sorted.blocks.inside d
  rw [v₀.sorted.bit t f h₀,tab_in _ _ h]

theorem Fusion.regular (v : Fusion a n r p) (sz : m = a.span) (eq : s.1 = sheet a a.plan)
    (u : Accept a χ g₀) : Script.Regular s χ g₀ := by
  have pl : s.cuts = a.plan := congrArg Sheet.plan eq
  have pair (k) (h : k < s.cuts.1) (o) (l : pt s.cuts k ≤ o) (z : o < tip s.cuts k) :
      GoodPair χ g₀ o (masks s.1 o) (masks s.1 (o+1)) := by
    rw [pl] at h l z
    have j : o+1 < a.count := lt_of_le_of_lt z (v.sorted.blocks.room h)
    have i := Nat.lt_of_succ_lt j
    have y := (v.route.fromAt o i).2
    rw [eq]
    rcases v.next h l z with ⟨t,t₀,b,q,r⟩|⟨t,t₀,b,q,r⟩
    · have g := u.1 t t₀ b
      rw [q] at y
      rw [y] at g
      apply g.shift <;> intro j₀ w
      · rw [v.read i (w.trans_eq sz),read_high v.route q (Nat.lt_of_succ_lt t₀)]
      rw [v.read j (w.trans_eq sz),read_high v.route r t₀]
    have g := u.2 t t₀ b
    rw [q] at y
    rw [y] at g
    apply g.shift <;> intro j₀ w
    · rw [v.read i (w.trans_eq sz),read_low v.route q]
      rfl
    rw [v.read j (w.trans_eq sz),read_low v.route r]
    rfl
  exact ⟨fun k h o l z => many_at (pair k h o l z).1,
    fun k h o l z => (pair k h o l z).2.1,fun k h o l z => (pair k h o l z).2.2⟩

theorem Fusion.move_high (v : Fusion a n r p) (h : Adjacent a.upper o) :
    a.route.dest (o+1) = a.route.dest o+1 :=
  (v.route.next o (by rw [v.route.length];have := h.next;omega)
    (by rw [priorBit,ite_eq_left (Nat.lt_of_succ_lt h.next)];exact h.openAt)).2

theorem Fusion.move_low (v : Fusion a n r p) (h : Adjacent a.lower o) :
    a.lo (o+1) = a.lo o+1 := by
  rw [Raw.lo,Raw.lo,← Nat.add_assoc]
  exact (v.route.next _ (by rw [v.route.length];exact Nat.add_lt_add_left (Nat.lt_of_succ_lt h.next) _)
    (by simp [priorBit,not_lt.mpr (Nat.le_add_right _ _),h.openAt])).2

end NR53.Wedge.Spin.Deferred.Ledger.Masks.Palette
