import NR53.InitLabStart
import NR53.InitLabPatchCost
import NR53.FrostPin
import NR53.SkylarkChange
import NR53.ReedBounds

/-! Each root is initialized at most once. The cost includes computing all priorities and repairing the tree. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial
open Finset Skew Skew.Hubs Wedge Classical Phys Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {n m k i j t : ℕ}
  {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x old : Cabinet F}
  {P : H → FamilyOut F (Fin n)} {w : Look R x P}
  {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {u u' pins : Mem ℕ} {a b : Fin n}
open Reserve Reserve.Strand OrderTree
open Phys.Uncut.Timeline.Track

section
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ} {r : I → X}

theorem begin_dates_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (StartDates F) Calendar) (C : ℕ), ∀ v,
      (p.run v).1 = beginDates v ∧ (p.run v).2 ≤ C*((v.1+1)*logFactor v.1) := by
  let T := fun v : StartDates F => (((v.1+1)*logFactor v.1:ℕ):ℝ)
  have h : Budget T := fun v => Nat.one_le_cast.mpr
    (Nat.mul_pos (Nat.succ_pos _) (logFactor_pos _))
  have l (v : StartDates F) : (v.1:ℝ) ≤ T v :=
    Nat.cast_le.mpr ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (logFactor_pos _)))
  have q := Paid.input (F:=F) (a:=id (α:=StartDates F)) (T:=T)
  have g : Paid F id beginDates T :=
    paid_change (G:=firstValue) (D:=fun v : StartDates F => serial v.1) h l
      (fun _ => le_rfl) q.fst ((Fixed.num 0).paid _ h)
      ((fixed_emptyDate F (StartDates F)).paid _ h)
      (q.fst.seq (paid_serial h l)) ((fixed_first F).paid _ (fun _ => le_rfl))
  obtain ⟨p,C,b⟩ := g
  refine ⟨p,C,fun v => ⟨(b v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*(((v.1+1)*logFactor v.1:ℕ):ℝ) from (b v).2)

end

/-! Read the current length, height and top from the root clock and an original cold stack. Every field used here is a scalar projection or a single array lookup. -/
section
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ}

section

abbrev ReaderIn (F : Type) := Mem (Pile F) × PriceIndex × Calendar

def accessOf (y : ReaderIn F) : Access F := (y.1,y.2.1.1.1,y.2.2.1.2)

def heads (y : ReaderIn F) (i : ℕ) :=
  let p := y.2.1.1.1 i
  y.2.2.2.1 p

def current (y : ReaderIn F) (i : ℕ) :=
  (remaining y.2.2.1.1 (heads y i),liveHeight (accessOf y) i)

def afterTime (y : ReaderIn F) (dt : ℕ) := y.2.2.1.1+dt

def opened (y : ReaderIn F) (dt i : ℕ) :=
  (heads y i).1 = afterTime y dt

def peek (old : Cabinet F) (a : PriceIndex) (z : Calendar) : ReaderIn F :=
  ((thin old).2,a,z)

namespace InDate
variable (r : InDate w old z) (e : CountsFor w A)
include r e

theorem current_eq (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    current (peek old A z) i.val = ((x.2 i.val).1,(x.2 i.val).2.1) := by
  refine Prod.ext ?_ (r.cold.read_height i h (e.1.key i))
  change remaining z.1.1 (z.2.1 (A.1.1 i.val)) = _
  rw [e.1.key]
  exact r.live i h

theorem head_eq (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    (Pile.top (livePile (accessOf (peek old A z)) i.val)).1 = (Pile.top (x.2 i.val)).1 := by
  change (Pile.top (livePile (accessAt old A.1.1 z.1.2) i.val)).1 = _
  rw [Pile.top,r.cold.read_cells i h (e.1.key i)]
  rfl

theorem opened_iff (i : Fin n) :
    opened (peek old A z) (elapsed x) i.val ↔ w.opening (w.parts.ofAxis i) := by
  change dates z (A.1.1 i.val) = z.1.1 + elapsed x ↔ _
  rw [e.1.key,← opening_self w i,← r.is_open,Draw.due_at]
  have a := (w.guide.stage.pin i).isLt
  have b := w.pos
  omega

end InDate

end

/-! Before storing a newly hot axis, recover its actual length and height after the current event. This also covers a pop immediately followed by growth. -/
section

def predict (y : ReaderIn F) (dt i : ℕ) : (ℕ × ℕ) × ℕ :=
  let r := y.2.2.1.2 (y.2.1.1.1 i)
  let g := livePile (accessOf y) i
  if (heads y i).1 = afterTime y dt then
    (((Pile.top g).1,g.2.1-1),r+1)
  else ((remaining (afterTime y dt) (heads y i),g.2.1),r)

theorem after_len (t l b d : ℕ) (h : l ≠ 2) :
    remaining (t+d) (encode t l b) = if l = 1 then b-d else b := by
  by_cases e : l = 1
  · by_cases q : 0 < b
    · simp only [encode,ite_eq_right h,ite_eq_left (And.intro e q),remaining,
        ite_eq_right (show t+b ≠ 0 by omega),ite_eq_left e]
      omega
    simp [encode,e,show b = 0 by omega,remaining]
  simp [encode,h,e,remaining]

namespace InDate
variable (r : InDate w old z) (e : CountsFor w A)
include r e

theorem left (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    remaining (afterTime (peek old A z) (elapsed x)) (heads (peek old A z) i.val) =
      (w.stored i).1 := by
  change remaining (z.1.1+elapsed x) (z.2.1 (A.1.1 i.val)) = _
  rw [e.1.key,r.roots,rootEntry,ite_eq_left (w.guide.stage.fixed i),
    w.guide.stage.common,after_len _ _ _ _ h,← group_len w i h,w.cold_store h]
  split <;> rfl

theorem predict_eq (i : Fin n) (h : w.guide.stage.level i ≠ 2) :
    predict (peek old A z) (elapsed x) i.val =
      ((((hopBack x).2 i.val).1,((hopBack x).2 i.val).2.1),nextCount w z.1.2 i) := by
  have u : (peek old A z).2.2.1.2 ((peek old A z).2.1.1.1 i.val) =
      z.1.2 (w.guide.stage.pin i).val := congrArg z.1.2 (e.1.key i)
  have l : (livePile (accessOf (peek old A z)) i.val).2.1 = (x.2 i.val).2.1 :=
    congrArg Prod.snd (r.current_eq e i h)
  have p : (hopBack x).2 i.val = w.peel.pile i := w.registered.pop i
  have o : (heads (peek old A z) i.val).1 = afterTime (peek old A z) (elapsed x) ↔
      w.opening (w.parts.ofAxis i) := r.opened_iff e i
  rw [predict,nextCount,popIncrement,p,Peel.pile]
  by_cases a : w.opening (w.parts.ofAxis i)
  · simp only [ite_eq_left (o.mpr a),ite_eq_left a,u,l,r.head_eq e i h,Pile.pop]
    simp only [Pile.top,old_stack w i h]
  simp only [ite_eq_right (mt o.mp a),ite_eq_right a,u,l,r.left e i h,add_zero]
  rw [old_stack w i h]

end InDate

end

end

/-! Each old record is read in constant time, independently of its stack height or the number of old records in its group. -/
section
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ} {r : I → X}
variable {a : X → ReaderIn F} {q : X → ℕ × ℕ} {t i : X → ℕ}

theorem fixed_access (b : Fixed F a) : Fixed F (fun x => accessOf (a x)) :=
  b.fst.pair (b.snd.fst.fst.fst.pair b.snd.snd.fst.snd)

theorem fixed_remaining (b : Fixed F t) (e : Fixed F q) :
    Fixed F (fun x => remaining (t x) (q x)) :=
  Fixed.by_test (e.fst.eq (.num 0)) e.snd (e.fst.dec b)

theorem fixed_heads (b : Fixed F a) (j : Fixed F i) :
    Fixed F (fun x => heads (a x) (i x)) :=
  b.snd.snd.snd.fst.get (b.snd.fst.fst.fst.get j)

theorem fixed_predict (b : Fixed F a) (u : Fixed F t) (j : Fixed F i) :
    Fixed F (fun x => predict (a x) (t x) (i x)) := by
  have k := b.snd.fst.fst.fst.get j
  have v := b.snd.snd.fst.snd.get k
  have g := fixed_pile (fixed_access b) j
  have l := fixed_heads b j
  have d := b.snd.snd.fst.fst.inc u
  have h := g.snd.fst
  exact Fixed.by_test (l.fst.eq d)
    (((Front.top_cost g).fst.pair (h.dec (.num 1))).pair (v.inc (.num 1)))
    (((fixed_remaining d l).pair h).pair v)

end

/-! Only the opening roots and the old and new keys of edited axes can change the clock table. The set of keys is built by charged sparse writes. -/
section
variable {z : Calendar} {A A' : PriceIndex} {d roots : Ids}
  {I : Type*} {T : I → ℝ}
open Reserve.Bundle

def updatesAt (a b : PriceIndex) (d roots : Ids) :=
  (Reserve.Bundle.full (stamps a.1.1 b.1.1 d) roots).1

theorem updates_hit (a b : PriceIndex) (d roots : Ids) (i : ℕ) :
    Reserve.occurs (updatesAt a b d roots) i ↔
      hit (stamps a.1.1 b.1.1 d) i ∨ Reserve.occurs roots i :=
  Reserve.Bundle.full_hit (union3_exact ..) roots i

theorem updates_le (a b : PriceIndex) (d roots : Ids) :
    (updatesAt a b d roots).1 ≤ 3*d.1+roots.1 :=
  (full_bound (a:=stamps a.1.1 b.1.1 d) (union3_exact ..) roots).trans
    (Nat.add_le_add_right (stamps_le ..) _)

theorem updates_small (f : CountsFor w A) (g : CountsFor v A')
    {u : Reserve.Shelf} {s : Finset (Fin n)} (p : ListsAxes u s)
    (a : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card) :
    SparseKeys.Bounded n (updatesAt A A' u.1 roots) := by
  intro i h
  have y : Reserve.occurs (updatesAt A A' u.1 roots) ((updatesAt A A' u.1 roots).2 i) :=
    ⟨i,h,rfl⟩
  generalize (updatesAt A A' u.1 roots).2 i = j at y ⊢
  rw [updates_hit,stamps_seen] at y
  rcases y with (((⟨k,z,e⟩|⟨k,z,e⟩)|z)|z)
  · obtain ⟨l,_,rfl⟩ := (p.hit_iff _).mp z
    rw [← e,f.1.key]
    exact Fin.isLt _
  · obtain ⟨l,_,rfl⟩ := (p.hit_iff _).mp z
    rw [← e,g.1.key]
    exact Fin.isLt _
  · obtain ⟨l,_,rfl⟩ := (p.hit_iff _).mp z
    exact l.isLt
  exact roots_small a b z

/-! A shrinking root untouched at this stop retains its absolute time. The other inactive and fixed-length entries also retain their exact values. -/
theorem unopened (w : Look R x P) (i : Fin n)
    (e : w.guide.stage.pin i = i) (h : i ∉ w.openingRoots) :
    ¬w.opening (w.parts.ofAxis i) :=
  fun a => h (mem_filter.mpr ⟨mem_univ _,a,e⟩)

theorem length_step (w : Look R x P) (i : Fin n) (l : w.guide.stage.level i ≠ 2)
    (q : ¬w.opening (w.parts.ofAxis i)) :
    ((hopBack x).2 i.val).1 =
      if w.guide.stage.level i = 1 then (x.2 i.val).1 - elapsed x else (x.2 i.val).1 := by
  have h : (hopBack x).2 i.val = w.stored i := w.hold_stack q rfl
  rw [h,w.cold_store l]
  split <;> rfl

theorem strict_length (w : Look R x P) (i : Fin n)
    (e : w.guide.stage.pin i = i) (h : i ∉ w.openingRoots)
    (l : w.guide.stage.level i = 1) (p : 0 < (x.2 i.val).1) :
    elapsed x < (x.2 i.val).1 := by
  have a : elapsed x ≤ Front.due (armed x) (contact x) i.val := w.safe.1 i
  rw [w.delay_of_pin (i:=i) ⟨l,e,p⟩] at a
  exact lt_of_le_of_ne a (fun u => unopened w i e h
    ((w.flags i).mp ((w.flagged i).mpr ⟨l,p,u.symm⟩)))

theorem same_entry (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (i : Fin n) (t : ℕ) (h : i ∉ w.openingRoots)
    (p : w.guide.stage.pin i = i ↔ v.guide.stage.pin i = i)
    (l : v.guide.stage.pin i = i → w.guide.stage.level i = v.guide.stage.level i) :
    rootEntry w t i = rootEntry v (t+elapsed x) i := by
  by_cases e : w.guide.stage.pin i = i
  · simp only [rootEntry,ite_eq_left e,ite_eq_left (p.mp e),← l (p.mp e)]
    by_cases q : w.guide.stage.level i = 2
    · simp [encode,q]
    rw [length_step w i q (unopened w i e h)]
    by_cases b : w.guide.stage.level i = 1
    · by_cases a : 0 < (x.2 i.val).1
      · have g := strict_length w i e h b a
        have j := Nat.sub_pos_of_lt g
        simp only [encode,ite_eq_right q,ite_eq_left b,ite_eq_left (And.intro b a),
          ite_eq_left (And.intro b j),Prod.mk.injEq]
        have y : t+(x.2 i.val).1 = t+elapsed x+((x.2 i.val).1-elapsed x) := by omega
        simp [y]
      simp [encode,b,show (x.2 i.val).1 = 0 by omega]
    simp [encode,b]
  simp [rootEntry,e,mt p.mpr e]

theorem same_count (w : Look R x P) (u : Mem ℕ) (i : Fin n) (h : i ∉ w.openingRoots)
    (e : w.guide.stage.pin i = i) : u i.val = nextCount w u i := by
  rw [nextCount,popIncrement,ite_eq_right (unopened w i e h),e,add_zero]

/-! Stability of group slopes determines both the next pin status and the level at any root omitted from the sparse update list. -/
section
variable {u₀ : Reserve.Shelf} {s₀ : Finset (Fin n)}

theorem unchanged_at (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A')
    (p : ListsAxes u₀ s₀) (e : ∀ i ∉ s₀, w.guide.stage.pin i = v.guide.stage.pin i)
    (r : ∀ i ∉ s₀, w.guide.active i ↔ v.guide.active i)
    (a : Log.Listed roots w.openingRoots) (i : Fin n)
    (z : ¬Reserve.occurs (updatesAt A A' u₀.1 roots) i.val) :
    i ∉ w.openingRoots ∧ (w.guide.stage.pin i = i ↔ v.guide.stage.pin i = i) ∧
    (v.guide.stage.pin i = i → w.guide.stage.level i = v.guide.stage.level i) := by
  rw [updates_hit,not_or] at z
  have q : w.guide.stage.pin i = i ↔ v.guide.stage.pin i = i := by
    simpa only [Fin.val_inj] using (untouched f.1 g.1 p e z.1).2 i
  refine ⟨mt (a i).mp z.2,q,?_⟩
  intro h
  have b := quiet_slope v (i:=i) f g p e r (by rw [h];exact z.1)
  have y := f.slope i
  have t := g.slope i
  rw [q.mpr h] at y
  rw [h] at t b
  rw [y,t] at b
  have k := w.guide.stage.max i
  have j := v.guide.stage.max i
  split_ifs at b <;> omega

end

/-! Build each next clock entry by reading its old root once and evaluating the next group slope. Storage outside the computed update list is retained. -/
abbrev TransferIn (F : Type) := ℕ × ReaderIn F × PriceIndex × ℕ × Ids × Ids

def updateTime (v : TransferIn F) := afterTime v.2.1 v.2.2.2.1

def updateList (v : TransferIn F) :=
  updatesAt v.2.1.2.1 v.2.2.1 v.2.2.2.2.2 v.2.2.2.2.1

def stepValue (v : TransferIn F) (i : ℕ) : EntryValue :=
  let a := predict v.2.1 v.2.2.2.1 i
  (form v.2.2.1 (updateTime v) i a.1.1,a.2)

def advanceDates (v : TransferIn F) :=
  change v.1 (updateTime v) v.2.1.2.2 (updateList v) (stepValue v)

theorem fixed_time {u : X → TransferIn F} (b : Fixed F u) :
    Fixed F (fun x => updateTime (u x)) :=
  b.snd.fst.snd.snd.fst.fst.inc b.snd.snd.snd.fst

theorem fixed_value (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun x : TransferIn F × ℕ => stepValue x.1 x.2) := by
  have b := Fixed.var (F:=F) (X:=TransferIn F × ℕ)
  have q := fixed_predict b.fst.snd.fst b.fst.snd.snd.snd.fst b.snd
  exact (fixed_form b.fst.snd.snd.fst (fixed_time b.fst) b.snd q.fst.fst).pair q.snd

theorem InDate.value (r : InDate w old z) (f : CountsFor w A) (g : CountsFor v A')
    (roots d : Ids) (i : Fin n) :
    let q : TransferIn F := (n,peek old A z,A',elapsed x,roots,d)
    (stepValue q i.val).1 = rootEntry v (z.1.1+elapsed x) i ∧
    (v.guide.stage.level i ≠ 2 → (stepValue q i.val).2 = nextCount w z.1.2 i) := by
  dsimp only [stepValue]
  refine ⟨form_correct g i _ _ (fun h => ?_),fun h => ?_⟩
  · rw [r.predict_eq f i (mt (w.grows v i) h)]
  rw [r.predict_eq f i (mt (w.grows v i) h)]

/-! On every transition the very same sparse repair restores the pile invariant, the root table, and the data structure for minimum expiration times. -/
set_option maxHeartbeats 1000000 in
theorem InDate.advance (r : InDate w old z)
    (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (f : CountsFor w A) (g : CountsFor v A')
    {u₀ : Reserve.Shelf} {s₀ : Finset (Fin n)}
    (p : ListsAxes u₀ s₀) (e : ∀ i ∉ s₀, w.guide.stage.pin i = v.guide.stage.pin i)
    (l : ∀ i ∉ s₀, w.guide.active i ↔ v.guide.active i)
    (a : Log.Listed roots w.openingRoots) (b : roots.1 ≤ w.openingRoots.card) :
    InDate v old (advanceDates (n,peek old A z,A',elapsed x,roots,u₀.1)) := by
  let q : TransferIn F := (n,peek old A z,A',elapsed x,roots,u₀.1)
  let D := updatesAt A A' u₀.1 roots
  let T := z.1.1+elapsed x
  have c (i : Fin n) :
      ((advanceDates q).2.1 i.val,(advanceDates q).1.2 i.val) =
        if Reserve.occurs D i.val then stepValue q i.val else (z.2.1 i.val,z.1.2 i.val) :=
    changes n T z D (stepValue q) _
  change InDate v old (advanceDates q)
  refine ⟨r.cold.next v ?_,?_,repair_valid r.valid (updates_small f g p a b) (stepValue q) T⟩
  · intro i h y
    have m := c i
    by_cases u : Reserve.occurs D i.val
    · rw [ite_eq_left u] at m
      exact (congrArg Prod.snd m).trans ((r.value f g roots u₀.1 i).2 h)
    rw [ite_eq_right u] at m
    obtain ⟨a',i',_⟩ := unchanged_at v f g p e l a i u
    exact (congrArg Prod.snd m).trans (same_count w z.1.2 i a' (i'.mpr y))
  intro i
  have m := c i
  by_cases u : Reserve.occurs D i.val
  · rw [ite_eq_left u] at m
    exact (congrArg Prod.fst m).trans (r.value f g roots u₀.1 i).1
  rw [ite_eq_right u] at m
  obtain ⟨a',i',e'⟩ := unchanged_at v f g p e l a i u
  exact (congrArg Prod.fst m).trans ((r.roots i).trans (same_entry w v i _ a' i' e'))

/-! The sparse repair uses only the actual event list and the shared list of opening roots. Each address costs logarithmic time. -/
def transferUnits (v : TransferIn F) :=
  3*v.2.2.2.2.2.1 + v.2.2.2.2.1.1 + 1

def transferWork (v : TransferIn F) := transferUnits v * logFactor v.1

set_option maxHeartbeats 1200000 in
theorem advance_dates_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (TransferIn F) Calendar) (C : ℕ), ∀ v,
      (p.run v).1 = advanceDates v ∧
      (p.run v).2 ≤ C*((v.2.2.2.2.2.1+v.2.2.2.2.1.1+1)*logFactor v.1) := by
  let T := fun v : TransferIn F => (transferWork v:ℝ)
  have h : Budget T := fun v => Nat.one_le_cast.mpr
    (Nat.mul_pos (Nat.succ_pos _) (logFactor_pos _))
  have l (v : TransferIn F) (i : ℕ) (e : i ≤ transferUnits v) : (i:ℝ) ≤ T v :=
    Nat.cast_le.mpr (e.trans (Nat.le_mul_of_pos_right _ (logFactor_pos _)))
  have q := Paid.input (F:=F) (a:=id (α:=TransferIn F)) (T:=T)
  have m := paid_stamps q.snd.fst.snd.fst.fst.fst q.snd.snd.fst.fst.fst q.snd.snd.snd.snd.snd h
    (fun v => l v _ (by simp only [id,transferUnits]; omega))
  have d := Reserve.Strand.paid_full h m q.snd.snd.snd.snd.fst
    (fun v => l v _ (by simp only [id,transferUnits]; omega))
  have b (v : TransferIn F) : (updateList v).1+1 ≤ transferUnits v :=
    Nat.add_le_add_right (updates_le ..) 1
  have u := fixed_time (Fixed.var (F:=F) (X:=TransferIn F))
  have g : Paid F id advanceDates T :=
    paid_change (G:=stepValue) (D:=updateList) h
      (fun v => l v _ ((Nat.le_succ _).trans (b v)))
      (fun v => Nat.cast_le.mpr (Nat.mul_le_mul_right _ (b v)))
      q.fst (u.paid _ h) q.snd.fst.snd.snd d.fst
      ((fixed_value F).paid _ (fun _ => le_rfl))
  obtain ⟨p,C,hp⟩ := g
  refine ⟨p,C*3,fun v => ⟨(hp v).1,?_⟩⟩
  have y : (p.run v).2 ≤ C*transferWork v := by
    exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*(transferWork v:ℝ) from (hp v).2)
  rw [Nat.mul_assoc,← Nat.mul_assoc 3]
  exact y.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by unfold transferUnits; omega)))

end

end NR53.Front.Look.ScanEnv.Initial
