import NR53.RapidGate
import NR53.RapidJump
import NR53.SeekPaid
import NR53.RapidJob

/-! Every active subcell must contain its own pin. Absence of any other self-pin forces one unchanged cell. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Rapid
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
variable {w : Layer F} {l q m : ℕ}

def Holds (z : Layer F) := ∀ i < z.1.1.1, band z i = true →
  0 < (Pile.pop (z.2.2 i)).2.1 ∧ (Pile.top (z.2.2 i)).2.1 = pivot z

theorem Good.holds (g : Good n z) (a : pending z = true) (b : gate z 1 = true) :
    Holds z := by
  obtain ⟨_,_,_,_,f,_,_,_,j,d,_,_,_,u,r,h⟩ := g.opened a
  have v (i : Fin n) (e : f i = j) :
      0 < (Pile.pop (z.2.2 i.val)).2.1 ∧ (i = d.pin i → i = j) := by
    have k := (u.mask i).mpr e
    have l := i.isLt.trans_eq g.size.symm
    have t := (one_clear (g.sums i) (h i e) (band_info l k).1).mp
      (((g.focus a).gate_test.mp b) _ l k)
    rw [u.tip e,u.points.head i e,u.chosen,Fin.val_inj,Fin.val_inj] at t
    exact t
  intro i l k
  let o : Fin n := ⟨i,l.trans_eq g.size⟩
  have e : f o = j := (u.mask o).mp k
  have f := r.child o e
  have m := (v _ f.1).2 f.2.symm
  refine ⟨(v _ e).1,?_⟩
  change (Pile.top (z.2.2 o.val)).2.1 = _
  rw [u.tip e,u.points.head o e,m,u.chosen]

theorem Good.release (g : Good n z) (a : pending z = true) (b : gate z 1 = false) :
    funds n (kids z) + funds n (tail z) < funds n z := by
  obtain ⟨_,_,_,_,f,_,_,_,j,d,_,_,_,u,r,h⟩ := g.opened a
  apply lt_of_le_of_ne u.enough
  intro e
  apply Bool.false_ne_true
  refine b.symm.trans ((g.focus a).gate_test.mpr ?_)
  intro i l k
  let o : Fin n := ⟨i,l.trans_eq g.size⟩
  have y : f o = j := (u.mask o).mp k
  have v : fundsAt (kids z) o + fundsAt (tail z) o = fundsAt z o := by
    by_contra w
    have t := sum_lt_sum (s:=univ) (fun k _ => (u.spare k).1)
      ⟨o,mem_univ o,lt_of_le_of_ne (u.spare o).1 w⟩
    rw [sum_add_distrib] at t
    exact e.not_lt t
  obtain ⟨p,r⟩ := (u.spare o).2 v y
  apply (one_clear (g.sums o) (h o y) (band_info l k).1).mpr
  constructor
  · rw [(u.points.from_old o y).height,Pile.pop,← (u.old _ (u.here y)).height] at p
    exact p
  rw [u.tip y,u.points.head o y,u.chosen,Fin.val_inj]
  exact fun w => congrArg Fin.val (r w.symm).symm

/-! The first recursive call keeps the same mask and the second call at the next level is empty. -/
theorem band_def (z : Layer F) : band z = area z (pivot z) := rfl

structure Single (z : Layer F) : Prop where
  focus : Focus z
  live : Holds z
  ready : pending (kids z) = true
  pin : pivot (kids z) = pivot z
  equal : band (kids z) = band z
  quiet : pending (tail (kids z)) = false

theorem focus_pick {o : ℕ} (v : o < z.1.1.1) (a : active z o = true) :
    pending z = true ∧ pick z < z.1.1.1 ∧ active z (pick z) = true := by
  have k : active z (pick z) = true := (largest_spec _ (fun _ => 0) _ o v a).1
  have r : pick z < z.1.1.1 := by
    rcases largest_bound (active z) (fun _ => 0) z.1.1.1 with h|h
    · exact h
    change pick z = 0 at h
    omega
  exact ⟨by simp [Roll.pending,show z.1.1.1 ≠ 0 by omega,k],r,k⟩

theorem Good.single (g : Good n z) (a : pending z = true) (b : gate z 1 = true) :
    Single z := by
  have f := g.focus a
  have h := g.holds a b
  have s : (kids z).1.1.1 = z.1.1.1 := rfl
  have v (i) (l : i < z.1.1.1) : active (kids z) i = band z i := by
    by_cases u : band z i = true
    · have e := (h i l u).1
      simp only [active,kids,tab_in _ _ l,← band_def,u,ite_true,e,decide_true]
    simp [active,kids,tab_in _ _ l,← band_def,u,blankPile]
  have w (i) (l : i < z.1.1.1) (u : band z i = true) :
      (kids z).1.2.1 i = pivot z := by
    simp only [kids,tab_in _ _ l,← band_def,u,ite_true,(h i l u).2]
  obtain ⟨e,l,k⟩ := focus_pick (z:=kids z) f.valid ((v _ f.valid).trans f.self)
  have p : pivot (kids z) = pivot z := w _ l ((v _ l).symm.trans k)
  have r : band (kids z) = band z := by
    funext i
    rcases lt_or_ge i z.1.1.1 with l|l
    · change area (kids z) _ _ = _
      rw [area,s,tab_in _ _ l,v i l,p]
      by_cases y : band z i = true
      · simp [w i l y,y]
      simp [y]
    simp [band,area,s,tab_out _ _ l]
  refine ⟨f,h,e,p,r,?_⟩
  apply Bool.eq_false_iff.mpr
  intro y
  have m := (g.opened a).1
  have d := ((m.opened e).2.1.focus y)
  have u := (band_info d.valid d.self).1
  let i := pivot (tail (kids z))
  have l : i < z.1.1.1 := d.valid
  have j : band (kids z) i = true := by
    by_contra c
    have t : ¬area (kids z) (pivot (kids z)) i = true := c
    change 0 < ((tail (kids z)).2.2 i).2.1 at u
    simp only [tail,isolate,s,tab_in _ _ l,t,ite_false,Bool.false_eq_true] at u
    exact c (r.symm ▸ ((v i l).symm.trans (decide_eq_true u)))
  change 0 < ((tail (kids z)).2.2 i).2.1 at u
  simp [tail,isolate,s,tab_in _ _ l,← band_def,j,blankPile] at u

/-! After one pop the remaining arithmetic test is the original test shifted by one. -/
theorem child_cell {o : ℕ} (l : o < z.1.1.1) (b : band z o = true) :
    (kids z).2.2 o = Pile.pop (z.2.2 o) := by
  simp [kids,tab_in _ _ l,← band_def,b]

theorem child_price {o : ℕ} (l : o < z.1.1.1) (b : band z o = true) :
    (kids z).2.1 o = z.2.1 o + adjust o (pivot z) (z.2.2 (pivot z)).1 := by
  simp [kids,tab_in _ _ l,← band_def,b]

theorem Good.next_gate (g : Good n z) (a : pending z = true) (b : gate z 1 = true) (q : ℕ) :
    gate z (q+1) = true ↔ gate (kids z) q = true := by
  have y := g.single a b
  have f := g.focus a
  have k := (g.opened a).1.focus y.ready
  rw [f.gate_test,k.gate_test,y.equal,y.pin]
  refine forall_congr' fun i => forall_congr' fun l => forall_congr' fun m => ?_
  rw [child_cell l m,next_clear ((f.gate_test.mp b) _ l m)]

theorem total_lower {h : Pile F} {i : ℕ} (r : Pile.Sums i h) (t : q ≤ h.2.1) :
    Pile.total (Pile.sliceAt h q) ≤ Pile.total h := by
  induction q generalizing h with
  | zero => rw [Pile.slice_zero]
  | succ q ih =>
    have l : q ≤ (Pile.pop h).2.1 := by simp only [Pile.pop];omega
    rw [Pile.slice_step,r.total_pop (by omega)]
    exact (ih r.pop l).trans (Nat.le_add_left _ _)

/-! The endpoint view of the array equals a one-step pop followed by the remaining jump. -/
theorem Good.dist_step (g : Good n z) (s : Single z) (u : gate z q = true) :
    distance z (q+1) = (z.2.2 (pivot z)).1 + distance (kids z) q := by
  have f := s.focus
  have w := band_info f.valid f.self
  have r : Pile.Sums (pivot z) (z.2.2 (pivot z)) := g.sums ⟨_,f.valid.trans_eq g.size⟩
  have h := (clear_iff.mp (f.gate_test.mp u _ f.valid f.self)).1
  have y := total_lower r.pop (q:=q) (by simp only [Pile.pop];omega)
  simp only [distance,s.pin,child_cell f.valid f.self,Pile.slice_step]
  rw [r.total_pop w.1]
  omega

theorem agree {Y : Type} {x : Y} {f g : ℕ → Y} (b : ∀ i < n, f i = g i) :
    tab x n f = tab x n g := by
  funext i
  rcases lt_or_ge i n with l|l
  · rw [tab_in _ _ l,tab_in _ _ l,b _ l]
  rw [tab_out _ _ l,tab_out _ _ l]

theorem Good.jump_step (g : Good n z) (s : Single z) (u : gate z q = true) :
    jump z (q+1) = jump (kids z) q := by
  have d : (kids z).1.1.1 = z.1.1.1 := rfl
  simp only [jump,d,s.equal,s.pin,g.dist_step s u]
  refine Prod.ext (Prod.ext rfl (Prod.ext ?_ rfl)) (Prod.ext ?_ ?_)
  · apply agree
    intro i l
    by_cases y : band z i = true
    · simp only [y,ite_true,Pile.pin_step,child_cell l y,(s.live _ l y).2]
    simp [y]
  · apply agree
    intro i l
    by_cases y : band z i = true
    · simp only [y,ite_true,child_price l y,adjust]
      split_ifs <;> omega
    simp [y]
  · apply agree
    intro i l
    by_cases y : band z i = true
    · simp only [y,ite_true,Pile.slice_step,child_cell l y]
    simp [y]

/-! The aggregate record agrees on prices, length, mask and every field entry with the product of its two pieces. -/
section
open Branched.Reduce

theorem Good.merged_step (g : Good n z) (s : Single z) (u : gate z q = true) :
    merged z (q+1) = overlay n (Collect.line z (pivot z)) (merged (kids z) q) := by
  have f := s.focus
  have d : (kids z).1.1.1 = z.1.1.1 := rfl
  have y := g.dist_step s u
  have p : (kids z).2.1 (pivot z) = z.2.1 (pivot z) - ↑(z.2.2 (pivot z)).1 := by
    rw [child_price f.valid f.self]
    simp [adjust,sub_eq_add_neg]
  simp only [merged,overlay,Collect.line,column,← band_def,d,s.equal,s.pin,p,y]
  refine Prod.ext ?_ ?_
  · simp only [Prod.mk.injEq,true_and,and_true]
    omega
  rw [← g.size]
  apply agree
  intro i l
  rw [tab_in _ _ l,tab_in _ _ l]
  by_cases a : band z i = true
  · have r : Pile.Sums i (z.2.2 i) := g.sums ⟨_,l.trans_eq g.size⟩
    have b := r.factor_pop (band_info l a).1
    simp only [a,ite_true,Pile.slice_step,child_cell l a,b,decide_eq_true_eq]
    by_cases v : i = pivot z
    · simp [v]
      abel
    simp [v,Ne.symm v]
    abel
  have v : pivot z ≠ i := by rintro rfl;exact a f.self
  simp [a,v]

theorem Good.push_step (g : Good n z) (s : Single z) (u : gate z q = true)
    (t : Replace.Packet F) :
    update n (Collect.line z (pivot z)) (update n (merged (kids z) q) t) =
      update n (merged z (q+1)) t := by
  rw [g.merged_step s u]
  exact fuse s.pin.symm s.equal.symm t

end

/-! Each maximal jump retires at least one unit from the run potential and its full length from the raw count. -/
structure Progress (n : ℕ) (z : Layer F) (q : ℕ) : Prop where
  inside : Good n (jump z q)
  smaller : Roll.depth (jump z q) < Roll.depth z
  runs : funds n (jump z q) + funds n (tail z) < funds n z
  size : mass n (jump z q) + mass n (tail z) + q ≤ mass n z

theorem Good.segment (g : Good n z) (a : pending z = true)
    (t : gate z q = true) (b : gate z (q+1) = false) :
    Progress n z (q+1) := by
  induction q generalizing z with
  | zero =>
    obtain ⟨y,_,l,_,_,_,_,_,_,_,_,_,_,u,_⟩ := g.opened a
    refine ⟨?_,?_,?_,?_⟩ <;> rw [g.jump_one (g.focus a)]
    · exact y
    · exact l
    · exact g.release a b
    exact u.sum.le
  | succ q ih =>
    obtain ⟨y,_,k,_,_,_,_,_,_,_,_,_,_,u,_⟩ := g.opened a
    have l := g.mono _ 1 (by omega) t
    have s := g.single a l
    have v := (g.next_gate a l q).mp t
    have r : gate (kids z) (q+1) = false := Bool.eq_false_iff.mpr fun h =>
      Bool.false_ne_true (b.symm.trans ((g.next_gate a l _).mpr h))
    obtain ⟨h,p,d,e⟩ := ih y s.ready v r
    have := u.enough
    have := u.sum
    refine ⟨?_,?_,?_,?_⟩ <;> rw [g.jump_step s t]
    · exact h
    · exact p.trans k
    · omega
    omega

theorem Good.saves (g : Good n z) (a : pending z = true) :
    Progress n z (width z) ∧ effort z ≤ 5*width z ∧ 0 < width z := by
  have f := g.focus a
  obtain ⟨l,t,b⟩ := Seek.spec f.begin
  refine ⟨?_,Seek.local_bound f.begin g.mono,l⟩
  have u := Nat.sub_add_cancel l
  have j := g.segment a t (by rw [u];exact b)
  rw [u] at j
  exact j

theorem Good.count (g : Good n z) : (Collect.extract z).1 = mass n z := by
  obtain ⟨_,_,_,_,_,_,_,c,y,f⟩ := g.shelves
  exact (mass_extract (b₀:=start z) c y f (Nat.lt_succ_self _)).trans (zero_add _)

/-! Changing the fuel above the depth, or replacing an accumulator by one with the same compressed contents, preserves the full packet. -/
section
open Branched.Reduce

def readBack (z : Layer F) (b : Replace.Packet F) :=
  (Collect.walk (Roll.depth z+1) z b).1

theorem Good.read_equal (g : Good n z) (v : Roll.depth z < e) (r : Roll.depth z < q)
    (k : pack n b₀ = pack n b₁) :
    pack n (Collect.walk e z b₀).1 = pack n (Collect.walk q z b₁).1 := by
  induction e generalizing z q b₀ b₁ with
  | zero => omega
  | succ e ih =>
    cases q with
    | zero => omega
    | succ q =>
      cases a : pending z
      · rw [Collect.done a,Collect.done a]
        exact k
      obtain ⟨y,t,l,m,_⟩ := g.opened a
      rw [Collect.step a,Collect.step a]
      dsimp only
      apply ih t (by omega) (by omega)
      rw [Collect.push,Collect.push,pack_add,pack_add,ih y (q:=q) (by omega) (by omega) k]

theorem Good.read_step (g : Good n z) (w : pending z = true) (b : Replace.Packet F) :
    pack n (readBack z b) =
      pack n (readBack (tail z) (Collect.push z (readBack (kids z) b))) := by
  obtain ⟨y,t,l,m,_⟩ := g.opened w
  unfold readBack
  rw [Collect.step w]
  dsimp only
  apply t.read_equal m (Nat.lt_succ_self _)
  rw [Collect.push,Collect.push,pack_add,pack_add,y.read_equal l (Nat.lt_succ_self _) (b₀:=b) rfl]

theorem Good.expand (g : Good n z) (a : pending z = true) (t : gate z q = true)
    (b : Replace.Packet F) :
    pack n (Collect.push z (readBack (kids z) b)) =
      update n (merged z (q+1)) (pack n (readBack (jump z (q+1)) b)) := by
  induction q generalizing z with
  | zero =>
    have f := g.focus a
    rw [g.jump_one f,g.merged_one f,Collect.push,pack_add]
  | succ q ih =>
    have l := g.mono _ 1 (by omega) t
    have s := g.single a l
    have y := (g.opened a).1
    have r := (g.next_gate a l q).mp t
    have e (v : Replace.Packet F) : readBack (tail (kids z)) v = v := by
      rw [readBack,Collect.done s.quiet]
    rw [Collect.push,pack_add,y.read_step s.ready,e,ih y s.ready r,
      g.jump_step s t,g.push_step s t]

/-! Equality of all cells in the compressed physical archive. Nested traversals may use different numbers of calls. -/
theorem Good.at_width (g : Good n z) (a : pending z = true) (b : Replace.Packet F) :
    pack n (Collect.push z (readBack (kids z) b)) =
      update n (merged z (width z)) (pack n (readBack (jump z (width z)) b)) := by
  obtain ⟨l,t,_⟩ := Seek.spec (g.focus a).begin
  have y := g.expand a t b
  rw [Nat.sub_add_cancel l] at y
  exact y

theorem Good.exact (g : Good n z) (v : Roll.depth z < e)
    (k : pack n b₀ = pack n b₁) :
    pack n (walk e z b₀).1 = pack n (readBack z b₁) := by
  induction e generalizing z b₀ b₁ with
  | zero => omega
  | succ e ih =>
    cases a : pending z
    · rw [done a,readBack,Collect.done a]
      exact k
    obtain ⟨_,t,_,m,_⟩ := g.opened a
    have r := (g.saves a).1
    have w := r.smaller
    rw [step a,g.read_step a]
    dsimp only
    apply ih t (by omega)
    rw [push,pack_add,g.at_width a,ih r.inside (by omega) (b₁:=b₁) k]

theorem Good.same (g : Good n z) :
    pack n (extract z) = pack n (Collect.extract z) :=
  g.exact (Nat.lt_succ_self _) (b₀:=start z) rfl

end

end NR53.Phys.Reader.Collect.Rapid
