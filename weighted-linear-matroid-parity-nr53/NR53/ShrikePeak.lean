import NR53.TealRelay

/-! Count materialized entries along the path of ranks actually visited, with no charge proportional to skipped intervals. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot

section
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}

theorem Trip.notes (r : Trip u z t e j m l) : Notes u.s.1.1 z.s.1.1 (t+l) := by
  induction r with
  | endAt g => exact g.notes
  | go g _ _ _ p _ ih =>
    exact (g.notes.trans (p.notes.trans ih)).mono (by omega)

theorem Scanned.notes (r : Scanned u s d₀ T t e j m l) : Notes u.s.1.1 s.1.1 (t+l) := by
  obtain ⟨z,_,_,_,_,_,_,d,g,rfl,_,_⟩ := r.history
  exact (d.notes.trans g.notes).mono (by omega)

theorem Scanned.memo_ref (r : Scanned u s d₀ T t e j m l) :
    s.1.1.2.1.1 = (c.saved,c.pins) := by
  obtain ⟨z,_,_,_,_,_,_,_,g,_⟩ := r.history
  exact g.fixed.2.1.trans z.labels

/-! Every raw nonzero entry at the end is on the actual list, even for a permanent group that was touched only once. -/
def recordedKeys (s : Pause F) : Ids := s.1.1.2.2.2

theorem Scanned.recorded (r : Scanned h.beginAt s d₀ T t e j m l)
    {k : ℕ} (a : ¬Reserve.occurs (recordedKeys s) k) :
    (s.1.1.2.2.1.2 k).2.1 = 0 := by
  have d : HeadersListed h.beginAt.s.1.1 := fun _ v => (v rfl).elim
  exact by_contra fun q => a (r.notes.valid d k q)

theorem Scanned.recorded_length (r : Scanned h.beginAt s d₀ T t e j m l) :
    (recordedKeys s).1 ≤ c.billSize d₀ t m l := by
  have a : (recordedKeys s).1 ≤ 0+(t+l) := r.notes.length
  have b : m+l ≤ 24*(m+l)*(c.β+1) :=
    le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 24))
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  unfold billSize allowance
  omega

/-! The same scan credit bounds the cost of a second pass over the actually recorded keys. -/
section

def parentCredit (w : Look R x P) (β S : ℕ) (ρ : Fin n → ℕ) := fund w β ρ * S

include y in
theorem Scanned.recorded_fee (r : Scanned h.beginAt s d₀ T t e j m l) :
    (recordedKeys s).1*c.speed + parentCredit y c.β c.speed (w.nextOrder y d₀) ≤
      parentCredit w c.β c.speed c.ρ + c.changes := by
  have a : unitBudget c.β c.events.1 (ratePairs n x)*c.speed ≤ c.changes := by
    unfold changes renewal fullBudget
    exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.le_add_left ..)
  unfold parentCredit
  rw [← Nat.add_mul]
  refine (Nat.mul_le_mul_right _ ((Nat.add_le_add_right r.recorded_length _).trans
    (r.credit y rfl rfl))).trans ?_
  rw [Nat.add_mul]
  exact Nat.add_le_add_left a _

end

end

/-! Keys omitted by the two relabeling lists, the prefix and the explicit header log. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}
variable {h : Opening c tips roots}
variable (p : Scanned h.beginAt s d₀ T t e j m l)
  (hx : c.chart = litData (hopBack x).1.1) (r : logFactor n ≤ c.β)

section

structure QuietGroup (w : Look R x P) (y : Look w.peel.hubs (hopBack x) w.peel.parts)
    (c : w.ScanEnv) (s : Pause F) (roots : Ids) (k : ℕ) : Prop where
  away : untouchedKey w.guide.stage.pin (allEdits w y (c.changesAt s roots)) k
  same : ∀ i, (w.guide.stage.pin i).val = k ↔ (y.guide.stage.pin i).val = k
  past : ∀ i : Fin n, (y.guide.stage.pin i).val = k → extentOf (c.drawer s) ≤ i.val
  unlisted : ¬Reserve.occurs (recordedKeys s) k

theorem QuietGroup.kept (g : QuietGroup w y c s roots k)
    (e : (y.guide.stage.pin i).val = k) : i ∉ allEdits w y (c.changesAt s roots) :=
  g.away i ((g.same i).mpr e)

theorem QuietGroup.hub (g : QuietGroup w y c s roots k)
    (e : (y.guide.stage.pin i).val = k) : w.childHub i = y.guide.stage.pin i :=
  by_contra fun u => g.kept y e
    (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,u⟩)))

include p r in
theorem Scanned.quiet_velocity (g : QuietGroup w y c s roots k)
    (e : (w.guide.stage.pin i).val = k) :
    w.guide.velocity i = y.guide.velocity i :=
  fixed_velocity y i (fun l a =>
    let b := g.away l ((congrArg Fin.val a).trans e)
    ⟨(edit_pins y b).symm,p.edit_active y r h.list b⟩)

end

/-! The part of the axis array beyond the scanned prefix has no extra contacts. -/
section

include p y hx r

theorem Scanned.past_ledger (a : extentOf (c.drawer s) ≤ i.val) :
    c.ledger s i.val = Recall.none := by
  rcases p.ledger_min y hx r i with ⟨b,_⟩|⟨⟨j,v,_⟩,_⟩
  · exact b
  have b : Reserve.occurs (once (c.poolAt s)) j.val :=
    (p.targets_at y r).mpr ⟨j,(extra_iff y).mpr v.1,rfl⟩
  exact (a.not_gt (reached b (i.isLt.trans_eq (surface_size hx s).1.symm)
    (p.row_room y hx r j v))).elim

theorem Scanned.past_parent (a : extentOf (c.drawer s) ≤ i.val)
    (b : y.savedAt (c.slim s) i) :
    Chosen y.guide d₀.M i ∧ c.slim s i.val =
      (sooner (mainLabel n (d₀.M (w.afterHubs.ofAxis i)).time (c.office s).1.2.1)
        Recall.none).2 := by
  have e : c.slim s i.val = c.parents s i.val := by
    rw [p.slim_eq y hx r,clipped]
    split
    · rfl
    next q => exact (b.2 (by rw [p.slim_eq y hx r,clipped,ite_eq_right q])).elim
  have z : Chosen y.guide d₀.M i := by
    by_contra f
    exact a.not_gt (p.within_prefix y hx r ((p.rival_iff y hx r i).mpr
      ⟨⟨b.1,e ▸ b.2⟩,f⟩))
  refine ⟨z,?_⟩
  rw [e,parents,stored_at,p.response_at y,ite_eq_left z,p.past_ledger y hx r a]

end

/-! An untouched label is decoded by the same forward and reverse log used by the scan. -/
section

include p in
theorem Scanned.prior_stamp (d : w.PriorName c.ρ n k) :
    (sooner (mainLabel n (nameTime s k) (c.office s).1.2.1) Recall.none).2 =
      successorCode s k := by
  rcases d with rfl|⟨i,a,_,rfl⟩
  · simp [nameTime,nameAt,successorCode,mainLabel,Recall.origin,sooner,Recall.none]
  obtain ⟨z,_,eq,lt,back,e⟩ := p.chosen_code a
  have q : (c.office s).1.2.1 (d₀.order z) = z.val+1 := back
  simp [eq,mainLabel,lt.ne',Recall.slot,sooner,Recall.none,q,e]

end

/-! A passive axis in an unchanged group belongs to a live cell, addressed at that group. -/
section

include p in
theorem Scanned.quiet_live (g : QuietGroup w y c s roots (y.guide.stage.pin i).val)
    (v₀ : y.guide.velocity i = 1) :
    (d₀.M (w.afterHubs.ofAxis i)).live ∧
    Reserve.addr w.afterHubs (w.afterHubs.leader d₀.M (w.afterHubs.ofAxis i)) =
      (y.guide.stage.pin i).val := by
  obtain ⟨_,_,_,q⟩ := p.complete.1
  let d := (w.scan_closed c.ranked c.schedule y.res q).1
  obtain ⟨j,f⟩ := passive_start (w:=y) v₀ (w.nextOrder y d₀)
  have e : y.guide.stage.pin j = y.guide.stage.pin i :=
    congrArg Subtype.val (y.same_cluster.mpr f.same)
  have l := d.living y.guide f.active
  rw [narrow_same ((g.hub y (congrArg Fin.val e)).trans (e.trans (g.hub y rfl).symm))] at l
  let a := (d₀.M (w.afterHubs.ofAxis i)).pin
  have r' : y.guide.point a = y.guide.point i := y.guide.group.mpr (d.same (d.anchor _))
  have e' : y.guide.stage.pin a = y.guide.stage.pin i :=
    congrArg Subtype.val (y.same_cluster.mpr r')
  exact ⟨l,congrArg Fin.val ((g.hub y (congrArg Fin.val e')).trans e')⟩

end

/-! Use the directory invariant to recover the actual old pin and its named timestamp. -/
section

include p in
theorem Scanned.quiet_title (g : QuietGroup w y c s roots (y.guide.stage.pin i).val)
    (v₀ : y.guide.velocity i = 1) :
    let k := (y.guide.stage.pin i).val
    let b := d₀.M (w.afterHubs.ofAxis i)
    b.pin.val = c.pins k ∧ w.PriorName c.ρ n (c.old (c.pins k)) ∧
      b.time = nameTime s (c.old (c.pins k)) := by
  obtain ⟨A,_,f⟩ := p.named
  obtain ⟨live,addr⟩ := p.quiet_live y g v₀
  have d := f.directory.cells (w.afterHubs.ofAxis i)
  rw [p.memo_ref,Described,addr,ite_eq_left (p.recorded g.unlisted)] at d
  unfold DefaultTitle at d
  rw [addr] at d
  rcases d with d|⟨_,q,d⟩
  · exact (live.ne' (congrArg (fun x : Reserve.Header => x.2.1) d)).elim
  refine ⟨congrArg Prod.fst d,q,?_⟩
  refine (congrArg (fun x : Reserve.Header => x.2.1) d).trans ?_
  symm
  unfold nameTime
  conv => lhs; arg 1; change ((s.1.1.1.1.1,s.1.1.1.1.2),s.1.1.1.2.1,s.1.1.1.2.2); rw [f.frontier]
  exact w.label_read f.labels f.mixed q _

end

/-! In a full group the former distinguished passive axis is still the sole passive one. -/
section

include p r in
theorem Scanned.quiet_wide (g : QuietGroup w y c s roots (y.guide.stage.pin i).val)
    (v₀ : y.guide.velocity i = 1) (a : y.res.full (w.afterHubs.ofAxis i)) :
    c.pins (y.guide.stage.pin i).val = i.val := by
  obtain ⟨j,f⟩ := passive_start (w:=y) v₀ (w.nextOrder y d₀)
  have e : y.guide.stage.pin j = y.guide.stage.pin i :=
    congrArg Subtype.val (y.same_cluster.mpr f.same)
  have u := (g.same j).mpr (congrArg Fin.val e)
  have b := (p.edit_active y r h.list (g.away j u)).mpr f.active
  obtain ⟨k,d,m,v⟩ := group_peak c.ranked c.memo c.peak b
  have w₁ : (w.guide.stage.pin k).val = (y.guide.stage.pin i).val :=
    (congrArg Fin.val (congrArg Subtype.val d)).trans u
  have b₁ : y.guide.velocity k = 1 := (p.quiet_velocity y r g w₁).symm.trans v.1
  have z := (y.guide.hot i).mpr a
  have k₀ := (same_passive y i k (Fin.ext ((g.same k).mp w₁))).mp b₁
  have i₀ := (same_passive y i i rfl).mp v₀
  rw [z,ite_eq_right (by decide : ¬(2:ℕ) = 1)] at i₀ k₀
  exact (congrArg c.pins u.symm).trans (m.trans (congrArg Fin.val (k₀.2.trans i₀.2.symm)))

end

/-! No per-axis rewrite is needed for a saved parent in a group absent from the update list. -/
section

include p hx r in
theorem Scanned.quiet_peak (g : QuietGroup w y c s roots (y.guide.stage.pin i).val)
    (b : y.savedAt (c.slim s) i) :
    c.pins (y.guide.stage.pin i).val = i.val ∧ w.PriorName c.ρ n (c.old i.val) ∧
      c.slim s i.val = successorCode s (c.old i.val) := by
  obtain ⟨a,e⟩ := p.past_parent y hx r (g.past i rfl) b
  obtain ⟨d,q,t⟩ := p.quiet_title y g b.1
  have z : c.pins (y.guide.stage.pin i).val = i.val := by
    rcases a with v|v
    · exact p.quiet_wide y r g b.1 v
    exact d.symm.trans (congrArg Fin.val v)
  rw [z] at q t
  rw [t] at e
  exact ⟨z,q,e.trans (p.prior_stamp q)⟩

end

end

end NR53.Front.Look.ScanEnv
