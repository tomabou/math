import NR53.PloverAux
import NR53.AlarmRead

/-! Obtain exact equality of the new physical arrays, including indices outside the live width. When no coefficient is supplied and no old top is needed the row entry stays fixed. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Phys.Uncut Phys.Reader.Collect Reserve.Borders
variable {ds : List Alarm.Record} {d₈ : Alarm.Record} {ρ₀ : Fin n → ℕ}
  {level₀ steps₀ dim₀ D₆ : ℕ} {base₀ : Mem ℕ} {T₀ : Finset ℕ}
  {v₇ : Continuation F} {al : Alert F} {x₀ : Cabinet F}
  {alerts : Mem (Alert F)} {p₀ : ScanPlan} {a₀ : Mem (Continuation F)}
open Reserve.Strand
variable {π₆ : Alarm.Plan} {r₁ s₁ : Mem F} {u₆ : Shears F}
  {v₈ : Continuation F} {b₅ : Reserve.Shelf} {z₆ : Finset (Fin n)}
open Archive.Wide Initial
variable {pops pins : Mem ℕ} {d roots : Ids} {mask : Mem Bool}
  {B : Basket} {s : Archive.Wide.Seed F}
  {y : Look w.peel.hubs (hopBack x) w.peel.parts}
  {a₁ : Filing} {raw : Mem (Pile F)}
variable {a₂ : Filing} {g₀ : Reserve.Shelf} {h₀ : Mem (Pile F)}
  {I : Type*} {T : I → ℝ} {Y : Type}
variable {r₂ r₃ : Mem F} {p₆ : Mem ℕ}

theorem valid_index (a : ListsAxes b₅ z₆) (h : occurs b₅.1 k) : k < n := by
  obtain ⟨i,t,rfl⟩ := (a.hit_iff k).mp h
  exact i.isLt

theorem row_steady (p : Mem ℕ) (z : Mem F) (g : ¬occurs u₆.2.1 k) (h : ¬occurs d k) :
    replayRow p u₆ raw d z k = z k := by
  rw [replayRow,stepDown,overWrite_read,ite_eq_right h,stepUp,overWrite_read,ite_eq_right g]

theorem replayRow_eq (a : Filed w.guide.stage.pin a₁) (e : ShearsFor w u₆)
    (q : HoldsRow w r₁) (b : ReadsCoeff w raw) (g : Releases w d) :
    replayRow a₁.1 u₆ raw d r₁ = (hopBack x).1.1.1.1.2.2.2 := by
  funext k
  by_cases h : k < n
  · let i : Fin n := ⟨k,h⟩
    exact (stepDown_at a b g (stepUp_at a e q) i).trans (w.next.root.data.input i).symm
  rw [row_steady _ _ (mt (valid_index e.2) h) (mt (g.small k) h),
    show r₁ = _ from q,inputRowAt,tab_out _ _ (le_of_not_gt h),
    (Archive.square_next x).columns _ ((w.next.root.data.length).le.trans (le_of_not_gt h))]

theorem holdsRow_next (y : Look w.peel.hubs (hopBack x) w.peel.parts) :
    HoldsRow y (hopBack x).1.1.1.1.2.2.2 := by
  unfold HoldsRow inputRowAt
  funext k
  by_cases h : k < n
  · rw [tab_in _ _ h]
  rw [tab_out _ _ (le_of_not_gt h),(Archive.square_next x).columns _
    ((w.next.root.data.length).le.trans (le_of_not_gt h))]

def childKeys (p : Mem ℕ) (h : Mem (Pile F)) (d : Ids) :=
  overWrite p (Reserve.Strand.pointers h) d

theorem childKeys_eq (a : LiveGroups w.guide.stage.pin a₁) (q : HeaderReads w raw)
    (g : Releases w d) :
    childKeys a₁.1 raw d = (hopBack x).1.1.1.1.2.1 := by
  funext k
  rw [childKeys,overWrite_read]
  by_cases h : k < n
  · let i : Fin n := ⟨k,h⟩
    have e : (hopBack x).1.1.1.1.2.1 k = (w.childHub i).val := w.next.root.data.hub i
    rw [e]
    split
    next v => exact q i (g.opens i v)
    next v => exact (a.key i).trans (congrArg Fin.val (g.quiet v).1)
  rw [ite_eq_right (mt (g.small k) h),a.outside _ (le_of_not_gt h)]
  exact (tab_out _ _ ((w.next.root.data.length).le.trans (le_of_not_gt h))).symm

/-! Work of each sparse row operation is linear in the actual list read. Duplicate visits, if supplied, are charged again. -/
abbrev RiseData (F : Type) := Mem ℕ × Shears F × Mem F
abbrev FallData (F : Type) := Mem ℕ × Mem (Pile F) × Ids × Mem F

theorem pay_up (x : I → RiseData F) (h : Budget T) (l : ∀ i, ((x i).2.1.2.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => stepUp (x i).1 (x i).2.1 (x i).2.2) T := by
  have b := Fixed.var (F:=F) (X:=RiseData F × ℕ)
  have z := b.fst.snd.snd
  have r := (Fixed.lit 0).sub (b.fst.snd.fst.fst.get b.snd)
  exact write_fixed ((z.get b.snd).add (r.mul (z.get (b.fst.fst.get b.snd))))
    Fixed.right.snd Fixed.right.fst.snd.fst x h l

theorem pay_down (x : I → FallData F) (h : Budget T) (l : ∀ i, ((x i).2.2.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => stepDown (x i).1 (x i).2.1 (x i).2.2.1 (x i).2.2.2) T := by
  have b := Fixed.var (F:=F) (X:=FallData F × ℕ)
  have z := b.fst.snd.snd.snd
  have r := (Front.top_cost (b.fst.snd.fst.get b.snd)).snd.snd.fst
  exact write_fixed ((z.get b.snd).add (r.mul (z.get (b.fst.fst.get b.snd))))
    Fixed.right.snd.snd Fixed.right.snd.fst x h l

theorem pay_childKeys (x : I → Mem ℕ × Mem (Pile F) × Ids)
    (h : Budget T) (l : ∀ i, ((x i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => childKeys (x i).1 (x i).2.1 (x i).2.2) T :=
  write_fixed (fixed_pointers Fixed.left.snd.fst Fixed.right) Fixed.left Fixed.right.snd x h l

abbrev ColumnData (F : Type) := (Mem ℕ × Shears F × Mem F) × Ids × Mem (Pile F)

def columnPass (x : ColumnData F) :=
  (childKeys x.1.1 x.2.2 x.2.1,replayRow x.1.1 x.1.2.1 x.2.2 x.2.1 x.1.2.2)

theorem pay_columnPass (x : I → ColumnData F) (h : Budget T)
    (l : ∀ i, ((x i).1.2.1.2.1.1:ℝ) ≤ T i) (q : ∀ i, ((x i).2.1.1:ℝ) ≤ T i) :
    Paid F x (fun i => columnPass (x i)) T := by
  have a := Paid.input (F:=F) (a:=x) (T:=T)
  have b := a.fst.seq (pay_up _ h l)
  have c := a.fst.fst.pair (a.snd.snd.pair a.snd.fst)
  have d := a.fst.fst.pair (a.snd.snd.pair (a.snd.fst.pair b))
  exact (c.seq (pay_childKeys _ h q)).pair (d.seq (pay_down _ h q))

/-! A third list consists of the named columns of all events including both directions. Every changed lit entry occurs in at least one of the three lists. -/
def flashed (d : Alarm.Record) : Ids :=
  (d.1,tab 0 d.1 (fun i => Alarm.col (d.2 i)))

theorem flashed_seen (h : Look.named d₈ j k) : occurs (flashed d₈) k := by
  obtain ⟨b,r,h,e⟩ := h
  refine ⟨r,h,?_⟩
  simp only [flashed,tab_in _ _ h,e,Alarm.col_directed]

def three (z v : Mem F) (a b c : Ids) :=
  overWrite (overWrite (overWrite z v a) v b) v c

theorem three_eq (z v : Mem F) (a b c : Ids)
    (g : ∀ i, ¬occurs a i → ¬occurs b i → ¬occurs c i → z i = v i) :
    three z v a b c = v := by
  funext i
  rw [three,overWrite_read,overWrite_read,overWrite_read]
  split_ifs <;> first | rfl | exact g i (by assumption) (by assumption) (by assumption)

theorem lit_eq (a : Filed w.guide.stage.pin a₁) (e : ShearsFor w u₆)
    (q : HoldsRow w r₁) (b : ReadsCoeff w raw) (g : Releases w d)
    (o : Output π₆ x d₈) :
    three (litData x.1.1).2.2.2 (litData (hopBack x).1.1).2.2.2
      u₆.2.1 d (flashed d₈) = (litData (hopBack x).1.1).2.2.2 := by
  apply three_eq
  intro j h f v
  simp only [litData,w.next.root.data.length,w.state.root.data.length]
  by_cases l : j < n
  · let i : Fin n := ⟨j,l⟩
    have y : (hopBack x).1.1.1.1.2.2.2 j = x.1.1.1.1.2.2.2 j := by
      rw [← replayRow_eq a e q b g,row_steady _ _ h f,show r₁ = _ from q,inputRowAt,
        tab_in _ _ l]
    rw [tab_in _ _ l,tab_in _ _ l]
    exact (quiet_light (w:=w) o i y (mt flashed_seen v)).symm
  rw [tab_out _ _ (le_of_not_gt l),tab_out _ _ (le_of_not_gt l)]

/-! Read one price from the lazy clock and compute the visible entry with two scalar tests. Range checks ensure no notification outside the domain can write a nonzero tail. -/
abbrev ShineArg (F : Type) := (ℕ × ℕ × ℤ) × Continuation F × Mem F

def lightEntry (y : ShineArg F) (i : ℕ) :=
  if i < y.1.1 then
    let t := y.1.2.1
    let v := y.2.1
    if y.1.2.2 - (t:ℤ) + assessed (atTime v t) v.2.2.2.2.1.2.2 i = 0
      then y.2.2 i else 0
  else 0

theorem light_eq (a : Carries w level₀ base₀ ρ₀ T₀ v₇) :
    lightEntry ((n,elapsed x,x.1.1.2.1),v₇,(hopBack x).1.1.1.1.2.2.2) =
      (litData (hopBack x).1.1).2.2.2 := by
  funext k
  simp only [lightEntry,litData,w.next.root.data.length]
  by_cases h : k < n
  · rw [tab_in _ _ h,ite_eq_left h,a.at_price ⟨k,h⟩]
    rfl
  rw [ite_eq_right h,tab_out _ _ (le_of_not_gt h)]

theorem fixed_assessed {v : X → Tariff F} {b : X → Mem ℤ} {i : X → ℕ}
    (c : Fixed F v) (u : Fixed F b) (a : Fixed F i) :
    Fixed F (fun x => assessed (v x) (b x) (i x)) := by
  have k := c.snd.snd.fst.get a
  have d := (c.snd.snd.snd.get k).fst.snd
  have t := (d.fst.eq (.num 0)).by_test (.int 0) c.fst
  have e := c.snd.fst.get k
  have q := d.snd.branch ((e.plus t).pair (.int 0)) (e.pair t)
  have p := (a.eq k).by_test q (q.snd.pair q.fst)
  exact (u.get a).plus (p.fst.minus p.snd)

theorem fixed_lightEntry {v : X → ShineArg F} {i : X → ℕ}
    (c : Fixed F v) (a : Fixed F i) :
    Fixed F (fun x => lightEntry (v x) (i x)) := by
  have h := c.snd.fst
  have b := fixed_assessed (fixed_atTime h c.fst.snd.fst)
    h.snd.snd.snd.snd.fst.snd.snd a
  have e := (c.fst.snd.snd.minus c.fst.snd.fst.asInt).plus b
  exact (a.lt c.fst.fst).by_test ((e.sameInt (.int 0)).by_test (c.snd.snd.get a) (.lit 0)) (.lit 0)

/-! Produce the columns of the alarm list explicitly. Each of the three sweeps evaluates the same scalar price predicate at the addresses it writes. -/
theorem pay_flashed (x : I → Alarm.Record) (h : Budget T) (l : ∀ i, ((x i).1:ℝ) ≤ T i) :
    Paid F x (fun i => flashed (x i)) T :=
  Paid.input.fst.pair (Fixed.left.payTab (.num 0)
    (Alarm.fixed_col (Fixed.left.snd.get Fixed.right)) x h l)

theorem pay_lamp (x : I → ShineArg F × Mem F × Ids) (h : Budget T)
    (l : ∀ i, ((x i).2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => overWrite (x i).2.1 (lightEntry (x i).1) (x i).2.2) T :=
  write_fixed (fixed_lightEntry Fixed.left.fst Fixed.right) Fixed.right.fst Fixed.right.snd x h l

abbrev LampData (F : Type) := (ShineArg F × Mem F) × Ids × Ids × Alarm.Record

def lamps (x : LampData F) :=
  three x.1.2 (lightEntry x.1.1) x.2.1 x.2.2.1 (flashed x.2.2.2)

theorem pay_lamps (x : I → LampData F) (h : Budget T)
    (l : ∀ i, ((x i).2.1.1:ℝ) ≤ T i) (q : ∀ i, ((x i).2.2.1.1:ℝ) ≤ T i)
    (r : ∀ i, ((x i).2.2.2.1:ℝ) ≤ T i) :
    Paid F x (fun i => lamps (x i)) T := by
  have a := Paid.input (F:=F) (a:=x) (T:=T)
  have f := a.fst.fst
  have b := (f.pair (a.fst.snd.pair a.snd.fst)).seq (pay_lamp _ h l)
  have c := (f.pair (b.pair a.snd.snd.fst)).seq (pay_lamp _ h q)
  have d := a.snd.snd.snd.seq (pay_flashed _ h r)
  exact (f.pair (c.pair d)).seq (pay_lamp _ h r)

/-! The physical row, the lit row and the new hub indices are reconstructed from the same input. The intermediate auxiliary row is shared. -/
abbrev RepairData (F : Type) := ((ℕ × ℕ × ℤ) × Continuation F) ×
  (Shears F × Mem F × Mem F) × (Ids × Mem (Pile F)) × Alarm.Record

def repairInput (x : RepairData F) : ColumnData F :=
  ((x.1.2.2.1.1.1.1,x.2.1.1,x.2.1.2.1),x.2.2.1)

def repairLamps (x : RepairData F) (row : Mem F) : LampData F :=
  (((x.1.1,x.1.2,row),x.2.1.2.2),x.2.1.1.2.1,x.2.2.1.1,x.2.2.2)

def showRows (x : RepairData F) : (Mem ℕ × Mem F) × Mem F :=
  let b := columnPass (repairInput x)
  (b,lamps (repairLamps x b.2))

def forRows (n t : ℕ) (origin : ℤ) (s : Continuation F) (u : Shears F)
    (z lit : Mem F) (e : Ids × Mem (Pile F)) (d : Alarm.Record) : RepairData F :=
  (((n,t,origin),s),(u,z,lit),e,d)

theorem rows_eq (a : Carries w level₀ base₀ ρ₀ T₀ v₇) (e : ShearsFor w u₆)
    (q : HoldsRow w r₁) (b : ReadsCoeff w raw) (g : Releases w d)
    (p : HeaderReads w raw) (o : Output π₆ x d₈) :
    showRows (forRows n (elapsed x) x.1.1.2.1 v₇ u₆ r₁ (litData x.1.1).2.2.2 (d,raw) d₈) =
      (((hopBack x).1.1.1.1.2.1,(hopBack x).1.1.1.1.2.2.2),(litData (hopBack x).1.1).2.2.2) := by
  have r := replayRow_eq a.counts.1 e q b g
  have k := childKeys_eq a.regime.1 p g
  change replayRow v₇.2.1.1.1.1 u₆ raw d r₁ = _ at r
  dsimp only [showRows,forRows,columnPass,repairInput,lamps,repairLamps]
  rw [r,k,light_eq a,lit_eq a.counts.1 e q b g o]

/-! A deterministic program supplies all three arrays in time linear in the number of forward shears, released candidates and recorded notifications, plus a constant. -/
def rowPrice (x : RepairData F) :=
  x.2.1.1.2.1.1 + x.2.2.1.1.1 + x.2.2.2.1 + 1

theorem fixed_repairInput (F : Type) [Field F] [DecidableEq F] :
    Fixed F (repairInput (F:=F)) := by
  have a := Fixed.var (F:=F) (X:=RepairData F)
  have m := a.snd.fst
  exact (a.fst.snd.snd.fst.fst.fst.fst.pair (m.fst.pair m.snd.fst)).pair a.snd.snd.fst

theorem fixed_lamps (F : Type) [Field F] [DecidableEq F] :
    Fixed F (fun x : RepairData F × Mem F => repairLamps x.1 x.2) := by
  have a := Fixed.var (F:=F) (X:=RepairData F × Mem F)
  have u := a.fst.fst
  have g := a.fst.snd
  have q := (u.fst.pair (u.snd.pair a.snd)).pair g.fst.snd.snd
  exact q.pair (g.fst.fst.snd.fst.pair (g.snd.fst.fst.pair g.snd.snd))

theorem rows_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (RepairData F) ((Mem ℕ × Mem F) × Mem F)) (C : ℕ), ∀ v,
      (p.run v).1 = showRows v ∧ (p.run v).2 ≤ C*rowPrice v := by
  let T := fun v : RepairData F => (rowPrice v:ℝ)
  have g : Budget T := Budget.of_nat (fun _ => Nat.succ_pos _)
  have u (v : RepairData F) : (v.2.1.1.2.1.1:ℝ) ≤ T v :=
    Nat.cast_le.mpr (by unfold rowPrice;omega)
  have z (v : RepairData F) : (v.2.2.1.1.1:ℝ) ≤ T v :=
    Nat.cast_le.mpr (by unfold rowPrice;omega)
  have l (v : RepairData F) : (v.2.2.2.1:ℝ) ≤ T v :=
    Nat.cast_le.mpr (by unfold rowPrice;omega)
  have b := ((fixed_repairInput F).paid id g).seq (pay_columnPass _ g u z)
  have m := (Paid.input.pair b.snd).thenFixed (fixed_lamps F) g
  obtain ⟨p,C,r⟩ := b.pair (m.seq (pay_lamps _ g u z l))
  refine ⟨p,C,fun v => ⟨(r v).1,?_⟩⟩
  exact_mod_cast (show ((p.run v).2:ℝ) ≤ C*(rowPrice v:ℝ) from (r v).2)

end NR53.Front.Look.ScanEnv
