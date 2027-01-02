import NR53.InitLabRateView
import NR53.SkylarkIdle
import NR53.RackInit

/-! When a class has no row, every non-hot exceptional rate away from the representative must come from its one other member. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv.Initial.Rates
open Finset Classical Skew Skew.Hubs Wedge
open Phys Phys.Bands Phys.Uncut Phys.Uncut.Timeline Phys.Uncut.Timeline.Track
open Reserve Reserve.Strand OrderTree
variable {F X Y : Type} [Field F] [DecidableEq F]
  {I : Type*} {T : I → ℝ} {r : I → X} {n m i j k t d : ℕ}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U}
  {R : Hubs D H} {x old : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {v : Look w.peel.hubs (hopBack x) w.peel.parts}
  {A B : PriceIndex} {e : Reserve.Shelf} {s : Finset (Fin n)}
open Alarm.Segments

def extra (A B : PriceIndex) (l : Ids) (i : ℕ) :=
  let D := stamps A.1.1 B.1.1 l
  hit D i ∨ (∃ j, hit D j ∧ alternative A.1 j = i) ∨ ∃ j, hit D j ∧ alternative B.1 j = i

theorem off_tip (o : Bands.Ordered n x) (b : x.1.1.1.1.1.2 = m)
    (f : CountsFor w A) (i : Fin n) (u : w.guide.stage.level i ≠ 2)
    (z : w.guide.stage.pin i ≠ i) (a : alternative A.1 (w.guide.stage.pin i).val ≠ i.val) :
    w.guide.velocity i = w.tone m i := by
  have r : w.hasRow m i := by
    by_contra t
    obtain ⟨r,s,y⟩ := w.cold_pair o b u t
    obtain ⟨j,g,p,l⟩ := f.1.alternate i
    have c := y i rfl
    have d := y j (Subtype.ext p)
    have e := y (w.guide.stage.pin i) (Subtype.ext (w.guide.stage.fixed i))
    have h : j ≠ i := fun q => a (g.trans (congrArg Fin.val q))
    grind
  have t := w.guide.stage.max i
  rw [w.guide.speed]
  simp only [tone,Look.moving,r,and_true,z,ite_false]
  split_ifs <;> omega

theorem idle_pair {i' : Fin n} (b : w.guide.stage.pin i' = v.guide.stage.pin i')
    (t : w.guide.stage.level i' = v.guide.stage.level i')
    (c : w.hasRow m i' ↔ v.hasRow m i') :
    Alarm.Segments.action (w.guide.velocity i') (v.guide.velocity i') =
      Alarm.Segments.action (w.tone m i') (v.tone m i') := by
  have a : w.guide.velocity i' = v.guide.velocity i' := by
    rw [w.guide.speed,v.guide.speed,b,t]
  have z : w.tone m i' = v.tone m i' := by
    have r : w.moving m i' ↔ v.moving m i' := and_congr (by rw [t]) c
    by_cases h : w.moving m i'
    · simp only [tone,ite_eq_left h,ite_eq_left (r.mp h)]
    simp only [tone,ite_eq_right h,ite_eq_right (mt r.mpr h)]
  rw [a,z]
  simp [Alarm.Segments.action]

/-! Untouched keys preserve their member set and level. At touched keys it suffices to inspect each edited address, both representatives, and one alternate per representative. -/
section

structure Transition (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
    (A B : PriceIndex) (l : Ids) : Prop where
  prior : CountsFor w A
  later : CountsFor v B
  changes : ∃ (d : Reserve.Shelf) (s : Finset (Fin n)), d.1 = l ∧ ListsAxes d s ∧
    (∀ i ∉ s, w.guide.stage.pin i = v.guide.stage.pin i) ∧
    (∀ i ∉ s, w.guide.active i ↔ v.guide.active i)

variable {l : Ids}

theorem Transition.off (a : Transition w v A B l) (o : Bands.Ordered n x)
    (b : x.1.1.1.1.1.2 = m) (i : Fin n) (h : ¬extra A B l i.val) :
    Alarm.Segments.action (w.guide.velocity i) (v.guide.velocity i) =
      Alarm.Segments.action (w.tone m i) (v.tone m i) := by
  obtain ⟨f,g,d,S,rfl,p,e,r⟩ := a
  have q : ¬hit (stamps A.1.1 B.1.1 d.1) i.val := fun u => h (.inl u)
  have l : i ∉ S := fun z => q ((stamps_seen ..).mpr (.inr ((p.has i).mpr z)))
  have u := e _ l
  by_cases y : hit (stamps A.1.1 B.1.1 d.1) (v.guide.stage.pin i).val
  · have z : v.guide.stage.pin i ≠ i := fun c => q (c ▸ y)
    have z' : w.guide.stage.pin i ≠ i := u ▸ z
    by_cases c : v.guide.stage.level i = 2
    · have j : w.guide.stage.level i = 2 :=
        (other_status w i i rfl z').mp ((r _ l).mpr ((other_status v i i rfl z).mpr c))
      rw [w.guide.speed,v.guide.speed,j,c,u]
      simp [Alarm.Segments.action,tone,Look.moving,j,c]
    have ha : alternative A.1 (w.guide.stage.pin i).val ≠ i.val :=
      fun t => h (.inr (.inl ⟨_,u.symm ▸ y,t⟩))
    have hb : alternative B.1 (v.guide.stage.pin i).val ≠ i.val :=
      fun t => h (.inr (.inr ⟨_,y,t⟩))
    rw [off_tip o b f i (mt (w.grows v i) c) z' ha,off_tip (o.hop w) b g i c z hb]
  have t := quiet_slope v f g p e r y
  rw [g.slope,← u,f.slope] at t
  have q₁ := w.guide.stage.max i
  have q₂ := v.guide.stage.max i
  have j : w.guide.stage.level i = v.guide.stage.level i := by
    split_ifs at t <;> omega
  apply idle_pair u j
  apply exists_congr
  intro k
  have v₀ := (untouched f.1 g.1 p e y).2 k
  exact and_congr ⟨fun g => Subtype.ext (Fin.ext (v₀.mp (congrArg Fin.val
      ((congrArg Subtype.val g).trans u)))),fun g => Subtype.ext ((Fin.ext
        (v₀.mpr (congrArg Fin.val (congrArg Subtype.val g)))).trans u.symm)⟩ Iff.rfl

end

/-! A pass over the row addresses suffices to determine which groups meet the row side. -/
def marked (m : ℕ) (a : PriceIndex) : Mem Bool :=
  (Reserve.Bundle.full Reserve.blank (keyList a.1.1 (serial m))).2

theorem marked_at (f : CountsFor w A) (c : m ≤ n) (i : Fin n) :
    marked m A (A.1.1 i.val) = true ↔ w.hasRow m i := by
  rw [marked,(Reserve.Bundle.full_exact blank_exact _).2,
    Reserve.Bundle.full_hit blank_exact,keyList_seen,f.1.key]
  simp only [serial_occurs]
  constructor
  · rintro (h|⟨j,r,q⟩)
    · simp [Reserve.hit,Reserve.blank] at h
    let k : Fin n := ⟨j,lt_of_lt_of_le r c⟩
    exact ⟨k,Subtype.ext (Fin.ext ((f.1.key k).symm.trans q)),r⟩
  rintro ⟨j,h,r⟩
  exact .inr ⟨j.val,r,(f.1.key j).trans (congrArg Fin.val (congrArg Subtype.val h))⟩

theorem paid_marked {u : I → ℕ} {a : I → PriceIndex}
    (y : Paid F r u T) (q : Paid F r a T)
    (h : Budget T) (b : ∀ i, (u i:ℝ) ≤ T i) :
    Paid F r (fun i => marked (u i) (a i)) T :=
  (paid_full h (Reserve.fixed_blank.paid _ h)
    (paid_keyList q.fst.fst (y.seq (paid_serial h b)) h b) b).snd

def physicalBand (l : Layout) (a : PriceIndex) (r : Mem Bool) (i : ℕ) :=
  2 * (if i < l.1.2 then i else l.1.2+(l.2.1 i).1) +
    if decide (groupSlope a (a.1.1 i) = -1) && r (a.1.1 i) then 1 else 0

theorem band_at (f : CountsFor w A) (c : old.1.1.1.1.1.2 ≤ n) (i : Fin n) :
    physicalBand (layoutFor old n d) A (marked old.1.1.1.1.1.2 A) i.val = w.band old i := by
  have q : BranchOrder.layout (BranchOrder.chart n old) i.val =
      BranchOrder.place (BranchOrder.chart n old) i.val := tab_in _ _ i.isLt
  have u : (decide (groupSlope A (A.1.1 i.val) = -1) &&
      marked old.1.1.1.1.1.2 A (A.1.1 i.val)) = true ↔ w.moving old.1.1.1.1.1.2 i := by
    rw [Bool.and_eq_true,decide_eq_true_eq,marked_at f c i,f.1.key,f.slope]
    unfold Look.moving
    split_ifs <;> simp_all only [true_and,false_and]
  simp only [physicalBand,layoutFor,BranchOrder.bundle,q,u,band,BranchOrder.bucket]
  rfl

/-! The sum of the two monotone codes can be probed without materializing their entries. -/
abbrev Prepared := Change × Mem Bool × Mem Bool

def prepare (p : Change) : Prepared :=
  (p,marked p.1.1.2 p.2.1,marked p.1.1.2 p.2.2.1)

def zone (z : Prepared) (j : ℕ) :=
  let i := z.1.1.2.2.2 j
  physicalBand z.1.1 z.1.2.1 z.2.1 i + physicalBand z.1.1 z.1.2.2.1 z.2.2 i

theorem fixed_band {l : X → Layout} {a : X → PriceIndex}
    {t : X → Mem Bool} {i : X → ℕ} (q : Fixed F l) (g : Fixed F a)
    (b : Fixed F t) (e : Fixed F i) :
    Fixed F (fun x => physicalBand (l x) (a x) (t x) (i x)) := by
  have k := g.fst.fst.get e
  have c := (e.lt q.fst.snd).by_test e (q.fst.snd.inc (q.snd.fst.get e).fst)
  have u := ((fixed_groupSlope g k).sameInt (.int (-1))).both (b.get k)
  exact ((Fixed.num 2).times c).inc (u.branch (.num 1) (.num 0))

theorem fixed_zone {p : X → Prepared} {j : X → ℕ} (q : Fixed F p) (a : Fixed F j) :
    Fixed F (fun x => zone (p x) (j x)) := by
  have i := q.fst.fst.snd.snd.snd.get a
  exact (fixed_band q.fst.fst q.fst.snd.fst q.snd.fst i).inc
    (fixed_band q.fst.fst q.fst.snd.snd.fst q.snd.snd i)

theorem paid_prepare {p : I → Change} (q : Paid F r p T) (h : Budget T)
    (b : ∀ i, ((p i).1.1.2:ℝ) ≤ T i) :
    Paid F r (fun i => prepare (p i)) T :=
  q.pair ((paid_marked q.fst.fst.snd q.snd.fst h b).pair
    (paid_marked q.fst.fst.snd q.snd.snd.fst h b))

theorem zone_rank {l : Ids} (f : CountsFor w A) (g : CountsFor v B)
    (b : BranchOrder.Short (BranchOrder.chart n old) d)
    (c : old.1.1.1.1.1.2 ≤ n) (i : Fin n) :
    zone (prepare (layoutFor old n d,A,B,l))
      (BranchOrder.ranks (BranchOrder.chart n old) d i.val) = w.band old i + v.band old i := by
  let j := BranchOrder.ranks (BranchOrder.chart n old) d i.val
  let L := layoutFor old n d
  change physicalBand L A _ (BranchOrder.undo _ d j) +
    physicalBand L B _ (BranchOrder.undo _ d j) = _
  unfold j L
  rw [BranchOrder.undone b i.isLt]
  exact congrArg₂ Nat.add (band_at f c i) (band_at g c i)

/-! The generated control values coincide with the two monotone band codes and predict the passive actions off the listed exceptions. -/
section

def oldCol (p : Change) := colRate p.1 p.2.1
def newCol (p : Change) := colRate p.1 p.2.2.1

def tagged (p : Change) :=
  (range p.1.1.1).filter fun j => extra p.2.1 p.2.2.1 p.2.2.2 (p.1.2.2.2 j)

structure Valid (p : Change) : Prop where
  sorted : Controlled p.1.1.1 (oldCol p) (newCol p) (zone (prepare p)) (8*p.1.1.2+2) (tagged p)
  undo : ∀ i < p.1.1.1, p.1.2.2.1 (p.1.2.2.2 i) = i

variable {l : Ids}

theorem Transition.valid (a : Transition w v A B l)
    (o : Bands.Ordered n x) (t : x.1.1.1.1.1.2 = old.1.1.1.1.1.2)
    (y : Bands.Ordered n old) (c : old.1.1.1.1.1.2 ≤ n) (z : w.Static old)
    (b : BranchOrder.Short (BranchOrder.chart n old) d) :
    Valid (layoutFor old n d,A,B,l) := by
  let p : Change := (layoutFor old n d,A,B,l)
  let r := BranchOrder.ranks (BranchOrder.chart n old) d
  have rank (i) (h : i < n) : ∃ j : Fin n, r j.val = i :=
    ⟨⟨_,(BranchOrder.inverse b h).1⟩,(BranchOrder.inverse b h).2⟩
  have q (i : Fin n) : zone (prepare p) (r i.val) = w.band old i + v.band old i :=
    zone_rank a.prior a.later b c i
  have u := w.static_next v z y
  have eq (i : Fin n) (h : r i.val ∉ tagged p) :
      Alarm.Segments.change (oldCol p) (newCol p) (r i.val) =
        Alarm.Segments.action (w.tone old.1.1.1.1.1.2 i) (v.tone old.1.1.1.1.1.2 i) := by
    have e : ¬extra A B l i.val := by
      apply mt _ h
      intro g
      refine mem_filter.mpr ⟨mem_range.mpr ((BranchOrder.rank_perm b).2 _ i.isLt),?_⟩
      change extra A B l (BranchOrder.undo (BranchOrder.chart n old) d
        (BranchOrder.ranks (BranchOrder.chart n old) d i.val))
      rwa [BranchOrder.undone b i.isLt]
    exact (congrArg₂ Alarm.Segments.action (col_rank a.prior b i)
      (col_rank a.later b i)).trans (a.off o t i e)
  refine ⟨?_,fun _ h => (BranchOrder.inverse b h).2⟩
  change Controlled n (oldCol p) (newCol p) (zone (prepare p)) _ (tagged p)
  constructor
  · intro i j f k
    obtain ⟨i,rfl⟩ := rank i (f.trans_lt k)
    obtain ⟨j,rfl⟩ := rank j k
    rw [q,q]
    exact Nat.add_le_add (w.band_mono y c z b f) (v.band_mono y c u b f)
  · intro j h
    obtain ⟨j,rfl⟩ := rank j h
    rw [q]
    change _ ≤ 8*old.1.1.1.1.1.2+2
    have := w.band_max old j
    have := v.band_max old j
    omega
  · intro i h
    obtain ⟨i,rfl⟩ := rank i h
    intro l
    rw [eq i l]
    unfold Alarm.Segments.passive Alarm.Segments.action tone
    split_ifs <;> simp
  intro i h j k
  obtain ⟨i,rfl⟩ := rank i h
  obtain ⟨j,rfl⟩ := rank j k
  intro e f g
  rw [q,q] at g
  have r₀ : w.band old i = w.band old j ∧ v.band old i = v.band old j := by
    rcases le_total (r i.val) (r j.val) with h|h <;>
      have f₀ := w.band_mono y c z b h <;> have f₁ := v.band_mono y c u b h <;> omega
  rw [eq i e,eq j f,w.tone_eq old r₀.1,v.tone_eq old r₀.2]

end

/-! List each affected address together with one alternate from each price index, without scanning any whole group. -/
abbrev Proposal := Change × Mem ℕ × Ids

def which (A B : PriceIndex) (D : Ids) (k : ℕ) :=
  if k < D.1 then D.2 k
  else if k < 2*D.1 then alternative A.1 (D.2 (k-D.1))
  else alternative B.1 (D.2 (k-2*D.1))

def choices (p : Change) := (stamps p.2.1.1.1 p.2.2.1.1.1 p.2.2.2).1

def trial (p : Change) (D : Ids) (k : ℕ) :=
  p.1.2.2.1 (which p.2.1 p.2.2.1 D k)

def twice (p : Change) (D : Ids) (k : ℕ) :=
  if k < 3*D.1 then trial p D k else trial p D (k-3*D.1) + 1

theorem which_all {l : Ids} (h : extra A B l i) :
    ∃ k < 3*(stamps A.1.1 B.1.1 l).1.1, which A B (stamps A.1.1 B.1.1 l).1 k = i := by
  let D := (stamps A.1.1 B.1.1 l).1
  change (∃ k < D.1, D.2 k = i) ∨
    (∃ j, (∃ k < D.1, D.2 k = j) ∧ alternative A.1 j = i) ∨
    ∃ j, (∃ k < D.1, D.2 k = j) ∧ alternative B.1 j = i at h
  change ∃ k < 3*D.1, which A B D k = i
  rcases h with ⟨k,u,t⟩|⟨j,⟨k,u,rfl⟩,t⟩|⟨j,⟨k,u,rfl⟩,t⟩
  · exact ⟨k,by omega,by rwa [which,ite_eq_left u]⟩
  · exact ⟨k+D.1,by omega,by rwa [which,ite_eq_right (by omega),ite_eq_left (by omega),
      Nat.add_sub_cancel]⟩
  exact ⟨k+2*D.1,by omega,by rwa [which,ite_eq_right (by omega),ite_eq_right (by omega),
    Nat.add_sub_cancel]⟩

theorem Valid.tag {p : Change} (h : Valid p) (r : i ∈ tagged p) :
    ∃ k < 3*(choices p).1, trial p (choices p) k = i := by
  obtain ⟨u,t⟩ := mem_filter.mp r
  obtain ⟨k,m,v⟩ := which_all t
  exact ⟨k,m,(congrArg (p.1.2.2.1) v).trans (h.undo i (mem_range.mp u))⟩

end NR53.Front.Look.ScanEnv.Initial.Rates
