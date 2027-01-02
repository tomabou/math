import NR53.BranchZoneMain
import NR53.BranchOrderProgram

/-! The indicator of the shortening groups with a row is monotone within each bucket. One scalar monotone code suffices for the whole permutation. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look
open Finset Skew Skew.Hubs Wedge Phys Phys.Bands
variable {F : Type} [Field F] {n t : ℕ} {base : Mem ℕ} {pivot : Bool}
  {p q : Fin n → ℤ} {h f : Fin n → Pile F} {i j k : Fin n} {L : Set (Fin n)}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  [DecidableEq F] {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
variable (w : Look R x P) (v : Look w.peel.hubs (hopBack x) w.peel.parts)
open Phys.BranchOrder
variable {x₀ : Cabinet F} {m d s : ℕ}
open Classical Stages
open Phys.Reader.Collect

section

include w

def band (x₀ : Cabinet F) (i : Fin n) :=
  2 * BranchOrder.bucket (chart n x₀) i.val + if w.moving x₀.1.1.1.1.1.2 i then 1 else 0

theorem band_max (x₀ : Cabinet F) (i : Fin n) :
    w.band x₀ i ≤ 4*x₀.1.1.1.1.1.2+1 := by
  have y : (chart n x₀).1.2 = x₀.1.1.1.1.1.2 := rfl
  have l := head_le (chart n x₀) i.val
  unfold band BranchOrder.bucket
  split_ifs <;> omega

theorem after_in_bucket (a : Bands.Ordered n x₀) (e : x₀.1.1.1.1.1.2 ≤ n) (z : w.Static x₀)
    (eq : BranchOrder.bucket (chart n x₀) i.val = BranchOrder.bucket (chart n x₀) j.val)
    (l : (seat x₀ i).2 ≤ (seat x₀ j).2) (u : w.moving x₀.1.1.1.1.1.2 i) :
    w.moving x₀.1.1.1.1.1.2 j := by
  have t : (seat x₀ i).1 = (seat x₀ j).1 := by
    unfold BranchOrder.bucket at eq
    split_ifs at eq
    · rw [Fin.ext eq]
    · omega
    · omega
    exact Nat.add_left_cancel eq
  obtain ⟨d,h⟩ := z i (by rw [u.1];decide)
  have p := follows a h.node e u.2 (i:=i) rfl t l
  have r : w.hasRow x₀.1.1.1.1.1.2 j := by
    rw [hasRow,w.group_eq p];exact u.2
  exact ⟨(w.group_level p).trans u.1,r⟩

theorem band_mono (a : Bands.Ordered n x₀) (e : x₀.1.1.1.1.1.2 ≤ n) (z : w.Static x₀)
    (h : Short (chart n x₀) d)
    (l : BranchOrder.ranks (chart n x₀) d i.val ≤ BranchOrder.ranks (chart n x₀) d j.val) :
    w.band x₀ i ≤ w.band x₀ j := by
  obtain ⟨u,t⟩ := increasing h i.isLt j.isLt l
  rcases u.eq_or_lt with q|q
  · have c := w.after_in_bucket a e z q (t q)
    unfold band
    split_ifs <;> first | omega | solve_by_elim
  unfold band
  split_ifs <;> omega

theorem tone_eq (x₀ : Cabinet F) (y : w.band x₀ i = w.band x₀ j) :
    w.tone x₀.1.1.1.1.1.2 i = w.tone x₀.1.1.1.1.1.2 j := by
  unfold band at y
  unfold tone
  split_ifs at y ⊢ <;> omega

end

/-! Any change involving a hot axis either disappears in the comparison or causes a strict increase of its own gauge. -/
section

include w

include v

def changedHot := univ.filter fun i => v.guide.stage.level i = 2 ∧
  (w.guide.stage.level i ≠ 2 ∨ w.guide.velocity i ≠ v.guide.velocity i)

theorem pay_hot (b : Ordered n x) :
    (w.changedHot v).card + w.totalAt ≤ v.totalAt := by
  have r : w.price = evalAt n (hopBack x).1.1.1.2 := w.priced.symm
  have earn (i) (u : v.guide.stage.level i = 2) :=
    Stage.gauge_gain (p:=w.price) (q:=v.price) w.stays (w.arrives.joins v.prefer)
      (fun j y z => by rw [r]; exact v.guide.decrease v.pos y z) u (w.link v b i)
  have gain (i) : w.unitAt i ≤ v.unitAt i := by
    by_cases h : v.guide.stage.level i = 2
    · exact (earn _ h).1
    have y := mt (w.grows v i) h
    rw [unitAt,Stage.gauge,ite_eq_right y]
    exact Nat.zero_le _
  apply Stage.pay_increments w.unitAt v.unitAt id (w.changedHot v) gain
  intro i h
  obtain ⟨hot,q⟩ := (mem_filter.mp h).2
  refine ⟨i,rfl,lt_of_le_of_ne (gain i) ?_⟩
  intro eq
  have old : w.guide.stage.level i = 2 := by
    by_contra a
    unfold unitAt Stage.gauge at eq
    rw [ite_eq_right a,ite_eq_left hot] at eq
    omega
  have u := ((earn i hot).2 eq).1
  have g : w.guide.stage.pin i = v.guide.stage.pin i := (w.stays i old).1.symm.trans u
  apply q.resolve_left (not_not.mpr old)
  rw [w.guide.speed,v.guide.speed,hot,old,g]

end

/-! Small shortening groups which do not meet a row contribute at most two axes per charged pivot. -/
section

include w

def loose (m : ℕ) (k : Fin n) :=
  univ.filter fun i => w.guide.stage.pin i = k ∧ w.guide.stage.level i = 1 ∧ ¬ w.hasRow m i

theorem loose_bound (a : Bands.Ordered n x) (b : x.1.1.1.1.1.2 = m) (k : Fin n) :
    (w.loose m k).card ≤ 2 := by
  by_cases g : (w.loose m k).Nonempty
  · obtain ⟨i,l⟩ := g
    obtain ⟨q,s,u⟩ := (mem_filter.mp l).2
    obtain ⟨r,t,z⟩ := w.cold_pair a b (by rw [s];decide) u
    have f : w.loose m k ⊆ {r,t} := by
      intro j e
      rw [mem_insert,mem_singleton]
      exact z j (Subtype.ext (((mem_filter.mp e).2.1).trans q.symm))
    exact (card_le_card f).trans ((card_insert_le ..).trans (by simp))
  rw [not_nonempty_iff_eq_empty.mp g]
  simp

def looseAt (m : ℕ) (Z : Finset (Fin n)) := Z.biUnion (w.loose m)

theorem loose_total (a : Bands.Ordered n x) (b : x.1.1.1.1.1.2 = m) (Z : Finset (Fin n)) :
    (w.looseAt m Z).card ≤ Z.card*2 := by
  apply card_biUnion_le.trans
  simpa only [sum_const,smul_eq_mul] using
    sum_le_sum (s:=Z) (fun k _ => w.loose_bound a b k)

theorem loose_paid {Z : Finset (Fin n)} (q : i ∉ w.looseAt m Z)
    (u : w.guide.stage.level i = 1) (z : ¬w.hasRow m i) :
    w.guide.stage.pin i ∉ Z := by
  intro h
  exact q (mem_biUnion.mpr ⟨_,h,mem_filter.mpr ⟨mem_univ _,rfl,u,z⟩⟩)

include v

def owed := univ.filter fun i => v.due i < w.due i

theorem owed_bound : (w.owed v).card + v.dueSum ≤ w.dueSum := by
  rw [owed,card_filter,dueSum,dueSum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have := w.due_le v i
  split <;> omega

theorem no_debit (q : w.guide.stage.pin i ∉ w.owed v) :
    ¬ w.opening (w.parts.ofAxis i) := by
  intro h
  have r : w.opening (w.parts.ofAxis (w.parts.hub (w.parts.ofAxis i))) := by
    rw [w.parts.own];exact h
  exact q (mem_filter.mpr ⟨mem_univ _,w.due_strict v _ r (w.parts.ofAxis i).property⟩)

end

/-! A newly shortening small child either keeps the old group or discharges its own pivot, including at simultaneous openings. -/
section

include w

include v

theorem inherited_at (h : v.guide.stage.level i = 1) (p : v.guide.stage.pin i = i)
    (e : i ∉ w.owed v) :
    w.guide.stage.pin i = i ∧ w.guide.stage.level i = 1 := by
  have c : w.guide.stage.level i ≠ 2 := mt (w.grows v i) (by omega)
  have b := w.cooler i c
  by_contra z
  apply e
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  rw [due,due,ite_eq_right c,ite_eq_right z]
  simp only [h,p,show (1:ℕ) ≠ 2 by decide,true_and,↓reduceIte]
  omega

theorem inherited_motion (h : v.guide.stage.level i = 1) (e : v.guide.stage.pin i ∉ w.owed v) :
    w.guide.stage.level i = 1 ∧ ¬ w.opening (w.parts.ofAxis i) := by
  have z := w.inherited_at v ((v.guide.stage.common i).trans h) (v.guide.stage.fixed i) e
  have a := (w.next_group v (by omega : v.guide.stage.level i ≠ 2)).1
  have t := v.group_pin i
  rw [a] at t
  have p := w.within_group t
  have q : v.guide.stage.pin i = w.guide.stage.pin i :=
    z.1.symm.trans (congrArg Subtype.val p)
  exact ⟨(w.group_level p).symm.trans z.2,w.no_debit v (q ▸ e)⟩

theorem stable_motion (l : v.guide.stage.level i < 2) (h : w.guide.stage.level i = 1)
    (q : ¬w.opening (w.parts.ofAxis i)) (m : ℕ) :
    w.guide.velocity i = v.guide.velocity i ∧ w.tone m i = v.tone m i := by
  obtain ⟨p,t⟩ := w.settled v i q l
  have y : v.guide.stage.level i = 1 := by omega
  have k := (w.next_group v l.ne).1.trans (w.hold_part q).1
  rw [w.guide.speed,v.guide.speed,p,y,h,tone,tone,moving,moving,hasRow,hasRow,k,h,y]
  exact ⟨rfl,rfl⟩

end

/-! Outside a paid exceptional set an unchanged pair of tones means no update, and a change of tone gives both true passive rates. -/
section

include w

include v

def unusual (m : ℕ) :=
  (w.fixedRows m ∪ v.fixedRows m) ∪
    (w.looseAt m (w.owed v) ∪ v.looseAt m (w.owed v)) ∪ w.changedHot v

theorem unusual_max (a : Bands.Ordered n x) (b : x.1.1.1.1.1.2 = m) :
    (w.unusual v m).card + w.totalAt + 4*v.dueSum ≤
      2*m + v.totalAt + 4*w.dueSum := by
  have q := (card_union_le ..).trans (Nat.add_le_add (w.rows_card m) (v.rows_card m))
  have r := (card_union_le ..).trans (Nat.add_le_add (w.loose_total a b (w.owed v))
    (v.loose_total (a.hop w) b (w.owed v)))
  have l := (card_union_le ..).trans (Nat.add_le_add q r)
  have h := (card_union_le _ (w.changedHot v)).trans (Nat.add_le_add l le_rfl)
  have z := w.owed_bound v
  have t := w.pay_hot v a
  unfold unusual
  omega

theorem ordinary_motion (e : i ∉ w.unusual v m) :
    (w.guide.velocity i = v.guide.velocity i ∧ w.tone m i = v.tone m i) ∨
    (w.guide.velocity i = w.tone m i ∧ v.guide.velocity i = v.tone m i) := by
  simp only [unusual,mem_union,not_or] at e
  by_cases u : v.guide.stage.level i = 2
  · have f : ¬ (w.guide.stage.level i ≠ 2 ∨ w.guide.velocity i ≠ v.guide.velocity i) :=
      fun t => e.2 (mem_filter.mpr ⟨mem_univ _,u,t⟩)
    simp only [not_or,not_not] at f
    exact .inl ⟨f.2,by simp [tone,moving,u,f.1]⟩
  have l : v.guide.stage.level i < 2 := lt_of_le_of_ne (v.guide.stage.max i) u
  by_cases y : w.guide.velocity i = w.tone m i
  · by_cases t : v.guide.velocity i = v.tone m i
    · exact .inr ⟨y,t⟩
    obtain ⟨h,q⟩ := v.cold_rate u e.1.1.2 t
    obtain ⟨g,a⟩ := w.inherited_motion v h (v.loose_paid e.1.2.2 h q)
    exact .inl (w.stable_motion v l g a m)
  obtain ⟨h,q⟩ := w.cold_rate (mt (w.grows v i) u) e.1.1.1 y
  exact .inl (w.stable_motion v l h (w.no_debit v (w.loose_paid e.1.2.1 h q)) m)

end

end NR53.Front.Look
