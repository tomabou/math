import NR53.SplitPinLife
import NR53.TourIndexTable

/-! The active axes are classified by current pivot. An entry stores the absolute end of its current run. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect.Splitter
open Roll Finset Rapid PriorityTree PriorityTree.Index
open Front
open scoped Classical
variable {F : Type} [Field F] {n i j q k H d : ℕ} {z w : Layer F}
  {s t : Finset ℕ} {r : Row} {R : PriorityTree.Index.Table} {ι : Type*} {X : Type}

def live (n : ℕ) (z : Layer F) := (range n).filter fun i => active z i = true

def due (d : ℕ) (z : Layer F) (i : ℕ) := d + life (z.2.2 i) (z.1.2.1 i)

def grid (d : ℕ) (z : Layer F) (s : Finset ℕ) := row z.1.2.1 (due d z) s

def Arranged (n d : ℕ) (z : Layer F) (R : PriorityTree.Index.Table) := Indexed n (grid d z (live n z)) R

theorem on_list : i ∈ live n z ↔ i < n ∧ active z i = true := by
  simp [live]

theorem positive (h : active z i = true) : 0 < due d z i := by
  have e : 0 < life (z.2.2 i) (z.1.2.1 i) := living.mpr (still_zero.mpr (of_decide_eq_true h))
  unfold due; omega

theorem grid_live :
    grid d z (live n z) j i ≠ 0 ↔ i < n ∧ active z i = true ∧ z.1.2.1 i = j := by
  rw [grid,cell,on_list]
  exact ⟨fun e => ⟨e.1.1,e.1.2,e.2.1⟩,fun e => ⟨⟨e.1,e.2.1⟩,e.2.2,(positive e.2.1).ne'⟩⟩

theorem band_live (g : Good n z) :
    band z i = true ↔ grid d z (live n z) (pivot z) i ≠ 0 := by
  rw [grid_live]
  by_cases h : i < n
  · simp [band,area,g.size,h]
  simp [band,area,g.size,tab_out _ _ (not_lt.mp h),h]

theorem last_active (g : Mem Bool) {m : ℕ} (x : i < m) (y : g i = true) :
    i ≤ largest g (fun _ => 0) m := by
  induction m with
  | zero => omega
  | succ m ih =>
    change i ≤ prefer g (fun _ => 0) m (largest g (fun _ => 0) m)
    by_cases e : g m = true
    · simp [prefer,e]; omega
    have h : i < m := lt_of_le_of_ne (by omega) fun v => e (v ▸ y)
    simpa [prefer,e] using ih h

theorem picked (a : pending z = true) : pick z < z.1.1.1 ∧ active z (pick z) = true := by
  unfold pending at a
  split at a
  · contradiction
  next h =>
    refine ⟨?_,a⟩
    have t := largest_bound (active z) (fun _ => 0) z.1.1.1
    change pick z < _ ∨ pick z = 0 at t
    omega

/-! The upper tree makes the same choice as the original scan, including the empty case and the order of ties. -/
theorem Arranged.index (u : Arranged n d z R) : Indexed n (grid d z (live n z)) R := u

theorem Arranged.on (u : Arranged n d z R) (g : Good n z) :
    Index.ready n R = pending z := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨_,_,e,_⟩ := u.index.selected h
    obtain ⟨m,x,_⟩ := grid_live.mp e
    have m' := m.trans_eq g.size.symm
    have y := (largest_spec (active z) (fun _ => 0) _ _ m' x).1
    rw [pending,ite_eq_right (by omega)]
    exact y
  intro h
  obtain ⟨l,r⟩ := picked h
  exact u.index.available (grid_live.mpr ⟨l.trans_eq g.size,r,rfl⟩)

theorem Arranged.chosen (u : Arranged n d z R) (g : Good n z) (a : pending z = true) :
    choice n R = pivot z := by
  obtain ⟨_,_,e,y⟩ := u.index.selected ((u.on g).trans a)
  obtain ⟨m,w,h⟩ := grid_live.mp e
  have t := last_active _ (m.trans_eq g.size.symm) w
  have b := picked a
  have v := y (pivot z) (pick z) (grid_live.mpr ⟨b.1.trans_eq g.size,b.2,rfl⟩)
  have k := le_antisymm t v
  exact h.symm.trans (congrArg z.1.2.1 k)

theorem Arranged.mask (u : Arranged n d z R) (g : Good n z) :
    (R.2 (pivot z)).2 = band z := by
  funext i
  exact Bool.eq_iff_iff.mpr (((u.index.entry _).mask _).trans (band_live g).symm)

theorem band_value (g : Good n z) (t : band z i = true) (d : ℕ) :
    grid d z (live n z) (pivot z) i = d + life (z.2.2 i) (pivot z) := by
  obtain ⟨l,c,e⟩ := grid_live.mp ((band_live (d:=d) g).mp t)
  have y : i ∈ live n z := on_list.mpr ⟨l,c⟩
  simp [grid,Index.row,y,e,due]

/-! The minimum in the chosen row is exactly the absolute depth of the next recursive call, with the right number of tied events. -/
def descend (z : Layer F) := jump z (Rapid.width z)

def leaving (n : ℕ) (z : Layer F) := (range n).filter fun i =>
  band z i = true ∧ life (z.2.2 i) (pivot z) = Rapid.width z

theorem leaves : i ∈ leaving n z ↔ i < n ∧ band z i = true ∧
    life (z.2.2 i) (pivot z) = Rapid.width z := by simp [leaving]

theorem Arranged.early (u : Arranged n d z R) (g : Good n z) (a : pending z = true) :
    key (root n (R.2 (pivot z))) = d + Rapid.width z := by
  obtain ⟨_,l,i,_,t,e⟩ := band_min g a
  have r := u.index.entry (pivot z)
  have w := r.present ((band_live g).mp t)
  have v := w.2.1
  rw [band_value g t d,← e] at v
  refine le_antisymm v ?_
  obtain ⟨m,h,y⟩ := r.minimum w.1
  have c := (band_live g).mpr h
  rw [band_value g c d] at y
  exact (Nat.add_le_add_left (l _ m c) d).trans_eq y

theorem Arranged.count (u : Arranged n d z R) (g : Good n z) (a : pending z = true) :
    ties (root n (R.2 (pivot z))) = (leaving n z).card := by
  rw [(u.index.entry (pivot z)).shows.multiple,u.early g a]
  congr 1
  ext i
  rw [leaves,equalAt,mem_filter,support,mem_filter,mem_range,← band_live g]
  by_cases y : band z i = true
  · simp [y,band_value g y]
  simp [y]

/-! A child keeps precisely those entries in the same row whose deadlines have not yet been reached. -/
section
open Front.Pile

theorem descends (g : Good n z) (h : i < n) (b : band z i = true) :
    (descend z).2.2 i = sliceAt (z.2.2 i) (Rapid.width z) ∧
    (descend z).1.2.1 i = lastPin (z.2.2 i) (pivot z) (Rapid.width z) := by
  simp [descend,jump,b,g.size,h]

theorem from_band (g : Good n z) (h : i ∈ live n (descend z)) :
    band z i = true := by
  obtain ⟨l,e⟩ := on_list.mp h
  by_contra y
  simp [active,descend,jump,g.size,l,y,blankPile] at e

theorem runs_out {x : Pile F} (b : ℕ) (u : q = life x b) :
    ¬(q < x.2.1 ∧ lastPin x b q = b) := by
  rintro ⟨h,w⟩
  refine (lt_irrefl q) (u ▸ ?_)
  apply living.mpr
  refine ⟨?_,?_⟩
  · rwa [← u]
  intro t l
  rcases l.eq_or_lt with e|e
  · rwa [e,← u]
  exact (living.mp e).2 _ le_rfl

theorem still_in (g : Good n z) (a : pending z = true) (h : i < n) (b : band z i = true) :
    (i ∈ live n (descend z) ∧ (descend z).1.2.1 i = pivot z) ↔ i ∉ leaving n z := by
  have v := (band_min g a).2.1 _ h b
  obtain ⟨e,w⟩ := descends g h b
  simp only [on_list,active,e,slice_height,decide_eq_true_eq,w,leaves,h,b,true_and]
  constructor
  · rintro t y
    exact runs_out _ y.symm ⟨by have := t.1; omega,t.2⟩
  intro u
  have l := living.mp (lt_of_le_of_ne v (Ne.symm u))
  exact ⟨by have := l.1; omega,l.2 _ le_rfl⟩

theorem departures (g : Good n z) (a : pending z = true) :
    (live n (descend z)).filter (fun i => (descend z).1.2.1 i ≠ pivot z) =
    (leaving n z).filter (fun i => active (descend z) i = true) := by
  ext i
  rw [mem_filter,mem_filter]
  by_cases h : i ∈ live n (descend z)
  · obtain ⟨l,c⟩ := on_list.mp h
    have u := still_in g a l (from_band g h)
    simpa [h,c,Ne] using not_congr u
  simp only [h,false_and,false_iff,not_and]
  exact fun e u => h (on_list.mpr ⟨(leaves.mp e).1,u⟩)

end

/-! After the minimum entries have been removed, the row is shared verbatim with the child directory. -/
def eraseAll (f : Mem ℕ) (s : Finset ℕ) := fun i => if i ∈ s then 0 else f i

theorem grid_right (g : Good n z) (a : pending z = true) (d : ℕ) :
    eraseAll (grid d z (live n z) (pivot z)) (leaving n z) =
    grid (d+Rapid.width z) (descend z) (live n (descend z)) (pivot z) := by
  funext i
  by_cases v : band z i = true
  · obtain ⟨l,t,y⟩ := grid_live.mp ((band_live (d:=d) g).mp v)
    have k := still_in g a l v
    by_cases e : i ∈ leaving n z
    · have o := mt k.mp (not_not.mpr e)
      simp [eraseAll,e,grid,Index.row,o]
    obtain ⟨h,w⟩ := k.mpr e
    have m := lt_of_le_of_ne ((band_min g a).2.1 i l v)
      (fun c => e (leaves.mpr ⟨l,v,c.symm⟩))
    have j := after (living.mp m)
    rw [eraseAll,ite_eq_right e,band_value g v]
    simp only [grid,Index.row,h,w,and_self,ite_true,due,(descends g l v).1]
    omega
  have t : i ∉ live n (descend z) := fun h => v (from_band g h)
  have e : i ∉ leaving n z := fun h => v (leaves.mp h).2.1
  have y : grid d z (live n z) (pivot z) i = 0 :=
    of_not_not (fun h => v ((band_live g).mpr h))
  rw [eraseAll,ite_eq_right e,y]
  simp [grid,Index.row,t]

theorem assemble (g : Good n z) (a : pending z = true)
    (p : Indexed n (grid (d+Rapid.width z) (descend z)
      ((leaving n z).filter (fun i => active (descend z) i = true))) R)
    (e : Holds n (eraseAll (grid d z (live n z) (pivot z)) (leaving n z)) r) :
    Arranged n (d+Rapid.width z) (descend z) (install n R (pivot z) r) := by
  rw [← departures g a] at p
  rw [grid_right g a] at e
  exact p.restore ((g.focus a).valid.trans_eq g.size) e

/-! Removing the selected row gives the exact directory for the sibling recursion. -/
theorem tail_at (g : Good n z) (h : i < n) :
    (tail z).2.2 i = if band z i then blankPile F else z.2.2 i := by
  by_cases e : area z (pivot z) i = true <;> simp [tail,isolate,g.size,h,band,e]

theorem tail_live (g : Good n z) : live n (tail z) =
    (live n z).filter (fun i => z.1.2.1 i ≠ pivot z) := by
  ext i
  rw [on_list,mem_filter,on_list]
  by_cases h : i < n
  · rw [active,tail_at g h]
    by_cases e : band z i = true
    · have v := (band_info (h.trans_eq g.size.symm) e).2
      simp [e,v,blankPile]
    rw [ite_eq_right e]
    have y : active z i = true → z.1.2.1 i ≠ pivot z :=
      fun t b => e ((band_live (d:=0) g).mpr (grid_live.mpr ⟨h,t,b⟩))
    change (i < n ∧ active z i = true) ↔ _
    exact ⟨fun t => ⟨t,y t.2⟩,And.left⟩
  simp [h]

theorem tail_eq (g : Good n z) (u : i ∈ live n (tail z)) :
    (tail z).2.2 i = z.2.2 i := by
  rw [tail_live g,mem_filter,on_list] at u
  rw [tail_at g u.1.1,ite_eq_right (fun h => u.2
    (band_info (u.1.1.trans_eq g.size.symm) h).2)]

theorem Arranged.rest (u : Arranged n d z R) (g : Good n z) (a : pending z = true) :
    Arranged n d (tail z) (install n R (pivot z) Index.blank) := by
  have h := u.index.cut ((g.focus a).valid.trans_eq g.size)
  rw [← tail_live g] at h
  apply h.relabel
  intro i v
  exact ⟨rfl,by rw [due,due,tail_eq g v];rfl⟩

/-! The accumulated signed price on each axis is unchanged when advancing a whole band in one step. -/
section
open Front.Pile

def balance (z : Layer F) (i : ℕ) := cash (z.2.2 i) i (z.1.2.1 i) (z.2.1 i)

theorem cash_down {x : Pile F} (u : Sums i x) (t : 0 < x.2.1) (j : ℕ) (p : ℤ) :
    cash (Pile.pop x) i (Pile.top x).2.1 (p + adjust i j x.1) = cash x i j p := by
  simp only [cash,u.head t,adjust,Nat.cast_add]
  split_ifs <;> simp only [Pile.pop] <;> omega

theorem equal_len (g : Good n z) (l : i < n) (a : active z i = true) :
    (z.2.2 i).1 = (z.2.2 (z.1.2.1 i)).1 := by
  obtain ⟨A,p,h,S,T,s,π,r,u,_⟩ := g.shelves
  let j : Fin n := ⟨i,l⟩
  have m := ((r.active_iff j).mp a).1
  have b := u _ m
  have e : A (A j) = A j := b.held
  have t : A (A j) ∈ S := e.symm ▸ m
  rw [r.head j m]
  exact (r.old j m).len.trans ((b.size j rfl).trans (r.old _ t).len.symm)

theorem credit_kids (g : Good n z) (l : i < n) (b : band z i = true) :
    balance (kids z) i = balance z i := by
  have t := l.trans_eq g.size.symm
  obtain ⟨u,c⟩ := band_info t b
  have y : (kids z).1.2.1 i = (Pile.top (z.2.2 i)).2.1 := by
    simp [kids,tab_in _ _ t,← band_def,b]
  have e := equal_len g l (show active z i = true from decide_eq_true u)
  rw [c] at e
  rw [balance,balance,child_cell t b,child_price t b,y,← e,c]
  exact cash_down (g.sums ⟨i,l⟩) u _ _

theorem credit_jump (g : Good n z) (a : pending z = true) (l : i < n) (b : band z i = true)
    (t : gate z q = true) : balance (jump z (q+1)) i = balance z i := by
  induction q generalizing z with
  | zero => rw [g.jump_one (g.focus a)];exact credit_kids g l b
  | succ q ih =>
    have m := g.mono _ 1 (by omega) t
    have v := g.single a m
    rw [g.jump_step v t]
    exact (ih (g.opened a).1 v.ready (by rw [v.equal];exact b)
      ((g.next_gate a m q).mp t)).trans (credit_kids g l b)

theorem credit_next (g : Good n z) (a : pending z = true) (l : i < n) (b : band z i = true) :
    balance (descend z) i = balance z i := by
  obtain ⟨h,t,_⟩ := Seek.spec (g.focus a).begin
  have w := credit_jump g a l b t
  rw [Nat.sub_add_cancel h] at w
  exact w

/-! A single saved layer and a common depth suffice for both recursions. No tables of shifted piles or prices are written. -/
section

theorem slice_twice (h : Pile F) (d q : ℕ) :
    sliceAt (sliceAt h d) q = sliceAt h (d+q) := by
  rw [slice_agrees,slice_agrees,slice_agrees,add_comm d q,Function.iterate_add_apply]

theorem pin_twice (h : Pile F) (j d q : ℕ) :
    lastPin (sliceAt h d) (lastPin h j d) q = lastPin h j (d+q) := by
  induction d generalizing h j with
  | zero => simp [lastPin,slice_zero]
  | succ d ih => rw [slice_step,pin_step,Nat.succ_add,pin_step,ih]

abbrev View (F : Type) := (ℕ × ℕ) × ℕ × Layer F
variable {v : View F}

def pile (v : View F) (i : ℕ) := sliceAt (v.2.2.2.2 i) v.2.1
def pin (v : View F) (i : ℕ) := lastPin (v.2.2.2.2 i) (v.2.2.1.2.1 i) v.2.1
def price (v : View F) (i : ℕ) := balance v.2.2 i - cash (pile v i) i (pin v i) 0

def lower (v : View F) (k : ℕ) : View F := (v.1,k,v.2.2)

structure Shadow (n : ℕ) (z : Layer F) (v : View F) : Prop where
  count : v.1.1 = n
  cap : ∀ i < n, (v.2.2.2.2 i).2.1 ≤ v.1.2
  stack : ∀ i ∈ live n z, pile v i = z.2.2 i
  center : ∀ i ∈ live n z, pin v i = z.1.2.1 i
  full : ∀ i ∈ live n z, balance v.2.2 i = balance z i

theorem Shadow.cost (u : Shadow n z v) (h : i ∈ live n z) :
    price v i = z.2.1 i := by
  rw [price,u.full _ h,u.stack _ h,u.center _ h]
  simp only [balance,cash];omega

theorem Shadow.right (u : Shadow n z v) (g : Good n z) : Shadow n (tail z) v := by
  have e (i) (h : i ∈ live n (tail z)) : i ∈ live n z := by
    rw [tail_live g] at h;exact (mem_filter.mp h).1
  refine ⟨u.count,u.cap,fun i h => (u.stack _ (e i h)).trans (tail_eq g h).symm,
    fun i h => u.center _ (e i h),?_⟩
  intro i h
  rw [u.full _ (e i h),balance,balance,tail_eq g h];rfl

theorem Shadow.left (u : Shadow n z v) (g : Good n z) (a : pending z = true) :
    Shadow n (descend z) (lower v (v.2.1+Rapid.width z)) := by
  have e (i) (h : i ∈ live n (descend z)) : i ∈ live n z ∧ z.1.2.1 i = pivot z := by
    obtain ⟨l,t,y⟩ := grid_live.mp ((band_live (d:=0) g).mp (from_band g h))
    exact ⟨on_list.mpr ⟨l,t⟩,y⟩
  refine ⟨u.count,u.cap,?_,?_,fun i h =>
    (u.full _ (e i h).1).trans (credit_next g a (on_list.mp h).1 (from_band g h)).symm⟩
  · intro i h
    rw [(descends g (on_list.mp h).1 (from_band g h)).1,← u.stack _ (e i h).1]
    exact (slice_twice ..).symm
  intro i h
  rw [(descends g (on_list.mp h).1 (from_band g h)).2,← (e i h).2,← u.stack _ (e i h).1,
    ← u.center _ (e i h).1]
  exact (pin_twice ..).symm

end

end

end NR53.Phys.Reader.Collect.Splitter
