import NR53.TieLabEconomyDirectory
import NR53.FrameRunApply
import NR53.StackRunPrefix

/-! Strict scalar backing for a translated slice of repeated-pivot runs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Relay
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ} {u : Postorder.Split.Table}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}

section

abbrev Entry := ℕ × ℤ × ℤ × ℕ
abbrev Signal (F : Type) := ℕ × ℕ × F
abbrev Bank (F : Type) := ℕ × Mem Entry × Mem (Signal F)
abbrev Image (F : Type) := (ℕ × Postorder.Split.Table) × Bank F

def schema (F : Type) [Field F] : NR53.Scope.Seal F (Bank F) :=
  .pair (.one (.nat 0))
    (.pair (.vec (.pair (.nat 0) (.pair (.int 0) (.pair (.int 0) (.nat 0)))))
      (.vec (.pair (.nat 0) (.pair (.nat 0) (.fld 0)))))

def size (z : Image F) := z.1.1 + z.2.1 * z.1.2.1
def locked (z : Image F) := (schema F).copy (size z) z.2
def source (z : Image F) : SourceTable (Bank F) ℕ := ((z.2,fun _ => 0),0,size z,1)

def signal (w : Bank F) (k i : ℕ) := w.2.2 (w.1*k+i)
def first (w : Bank F) (k i : ℕ) := (signal w k i).1
def whereAt (w : Bank F) (k i : ℕ) := (signal w k i).2.1
def mask (w : Bank F) (o i : ℕ) := !(decide (o < first w (w.2.1 o).2.2.2 i))
def flag (w : Bank F) (o : ℕ) : Replace.Directive :=
  let x := w.2.1 o
  (x.1,fun _ => 0,x.2.1,x.2.2.1,mask w o)

def coeff (w : Bank F) (o i : ℕ) : F :=
  let x := w.2.1 o
  let t := signal w x.2.2.2 i
  (if decide (i = x.1) then 1 else 0) + (if decide (o = t.2.1) then t.2.2 else 0)

def tape (z : Image F) : Replace.Packet F :=
  (z.1.1,(z.2.1,flag (locked z)),coeff (locked z))
def spans (z : Image F) : Fast.Ranges :=
  (z.1.2,first (locked z),whereAt (locked z))

variable {z : Image F}

theorem read_entry (l : o < z.1.1) : (locked z).2.1 o = z.2.2.1 o :=
  ite_eq_left (l.trans_le (Nat.le_add_right _ _))

theorem read_signal (b : k < z.1.2.1) (l : i < z.2.1) :
    signal (locked z) k i = signal z.2 k i :=
  ite_eq_left ((Flat.valid b l).trans_le (Nat.le_add_left _ _))

end

/-! One read of a mask or coefficient uses a fixed number of scalar lookups in the copied image. -/
section
variable {X : Type} {g : X → Bank F} {r s : X → ℕ}

theorem fix_signal (u : Fixed F g) (k : Fixed F r) (i : Fixed F s) :
    Fixed F (fun x => signal (g x) (r x) (s x)) :=
  u.snd.snd.get ((u.fst.times k).inc i)

theorem fix_mask (u : Fixed F g) (o : Fixed F r) (i : Fixed F s) :
    Fixed F (fun x => mask (g x) (r x) (s x)) :=
  (o.lt (fix_signal u (u.snd.fst.get o).snd.snd.snd i).fst).neg

theorem fix_coeff (u : Fixed F g) (o : Fixed F r) (i : Fixed F s) :
    Fixed F (fun x => coeff (g x) (r x) (s x)) := by
  have t := u.snd.fst.get o
  have a := fix_signal u t.snd.snd.snd i
  exact ((i.eq t.fst).branch (.lit 1) (.lit 0)).add
    ((o.eq a.snd.fst).branch a.snd.snd (.lit 0))

theorem make_flag (a : ι → Bank F × ℕ) (w : ι → Mem ℕ) :
    Makes F w a (fun i => flag (a i).1 (a i).2) (fun _ => 1) := by
  have v := Fixed.var (F:=F) (X:=Bank F × ℕ)
  have t := v.fst.snd.fst.get v.snd
  have u := Fixed.var (F:=F) (X:=(Bank F × ℕ) × ℕ)
  have h : ∀ _ : ι, 1 ≤ (1:ℕ) := fun _ => le_rfl
  have f : Makes F w a (fun i => mask (a i).1 (a i).2) (fun _ => 1) :=
    Makes.array h (Makes.fixed (fix_mask u.fst.fst u.fst.snd u.snd) _ _ (fun _ => le_rfl))
  exact (Makes.fixed t.fst a w h).pair ((Makes.fixed (Fixed.int 0).empty a w h).pair
    ((Makes.fixed t.snd.fst a w h).pair ((Makes.fixed t.snd.snd.fst a w h).pair f)))

theorem paid_source (a : ι → Image F) (h : Budget T) :
    Paid F a (fun i => source (a i)) T := by
  have y := Fixed.var (F:=F) (X:=Image F)
  have t := y.fst.fst.inc (y.snd.fst.times y.fst.snd.fst)
  exact ((y.snd.pair (Fixed.num 0).empty).pair
    ((Fixed.num 0).pair (t.pair (.num 1)))).paid a h

theorem install_grid (a : ι → Image F)
    (h : ∀ i, (size (a i):ℝ)+1 ≤ T i) (q : ∀ i, 1 ≤ Q i)
    {f : Bank F → Grid X} (b : Fixed F (fun z : (Bank F × ℕ) × ℕ => f z.1.1 z.1.2 z.2)) :
    Paced F a (fun i => f (locked (a i))) T Q := by
  have p : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (h i)
  refine ((paid_source a p).paced _).seq ?_
  refine Paced.install (schema F) (fun i => source (a i)) ?_ h q
  exact Makes.array (fun _ => le_rfl) (Makes.fixed b _ _ (fun _ => le_rfl))

end

/-! Issuing the translated packet together with both directories has linear time in the scalar backing. -/
theorem issue (a : ι → Image F)
    (h : ∀ i, (size (a i):ℝ)+1 ≤ T i) (q : ∀ i, 1 ≤ Q i) :
    Paced F a (fun i => (tape (a i),spans (a i))) T Q := by
  have p : Budget T := fun i => (le_add_of_nonneg_left (by positivity)).trans (h i)
  have flags : Paced F a (fun i => flag (locked (a i))) T Q := by
    refine ((paid_source a p).paced _).seq ?_
    refine Paced.install (schema F) (fun i => source (a i)) ?_ h q
    exact make_flag _ _
  have u := Fixed.var (F:=F) (X:=(Bank F × ℕ) × ℕ)
  have v := fix_signal u.fst.fst u.fst.snd u.snd
  have r := Paced.input (F:=F) (a:=a) (T:=T) (Q:=Q)
  have l := install_grid a h q (f:=first) v.fst
  have s := install_grid a h q (f:=whereAt) v.snd.fst
  have z := install_grid a h q (f:=coeff) (fix_coeff u.fst.fst u.fst.snd u.snd)
  exact (r.fst.fst.pair ((r.snd.fst.pair flags).pair z)).pair (r.fst.snd.pair (l.pair s))

/-! Translation works for restriction, extension by zero and a plain shift of record numbers. -/
section
open Wedge.Spin.Crop
variable {z : Image F} {src dst : Mem ℕ}

section

abbrev Request (F : Type) := (Fast.Input F × ℕ × ℕ) × ℕ × Mem ℕ × Mem ℕ

def request (y : Refill.File F) (vr : Fast.Ranges) (j l m : ℕ) (src dst : Mem ℕ) :
    Request F := (((y,vr),j,l),m,src,dst)

def base (r : Request F) := cut r.1.1.2.1 r.1.2.1
def stop (r : Request F) := cut r.1.1.2.1 (r.1.2.1+r.1.2.2)
def count (r : Request F) := stop r - base r
def endAt (r : Request F) (k : ℕ) := cut r.1.1.2.1 (r.1.2.1+k) - base r
def cuts (r : Request F) : Postorder.Split.Table :=
  (r.1.2.2,tab (0,0) (r.1.2.2+1) (fun k => (0,endAt r k)))

def info (r : Request F) (o h : ℕ) : Entry :=
  let t := r.1.1.1.flags (base r+o)
  (r.2.2.2 t.1,t.2.2.1,t.2.2.2.1,h-r.1.2.1)
def entry (r : Request F) (o : ℕ) := info r o (Fast.zone r.1.1.2.1 (base r+o))

def track (r : Request F) (k i : ℕ) : Signal F :=
  let t := r.2.2.1 i
  let h := r.1.2.1+k
  let a := r.1.1.2.2.1 h t
  let b := r.1.1.2.2.2 h t
  if t < r.1.1.1.width then
    (a-base r,b-base r,if b < base r then 0 else Fast.delta r.1.1.1 b t)
  else (endAt r (k+1),0,0)

def translate (r : Request F) : Image F :=
  ((count r,cuts r),r.2.1,tab (0,0,0,0) (count r) (entry r),
    Flat.image (0,0,0) r.1.2.2 r.2.1 (track r))

def packet (r : Request F) := tape (translate r)
def ranges (r : Request F) := spans (translate r)
def run (r : Request F) := (packet r,ranges r)
def report (r : Request F) (a : ℕ) (labels : Mem ℕ) (fees : Mem ℤ) :=
  emptyPage r.2.1 a labels fees (packet r)

structure Valid (r : Request F) : Prop where
  good : Fast.Good r.1.1.1 r.1.1.2
  room : r.1.2.1+r.1.2.2 ≤ r.1.1.2.1.1

variable {r : Request F}

theorem locate (v : Fast.Good y vr) (b : k < vr.1.1)
    (e : cut vr.1 k ≤ o) (w : o < cut vr.1 (k+1)) : Fast.zone vr.1 o = k := by
  obtain ⟨l,g,t⟩ := v.zone_valid (w.trans_le (v.partition.upper b))
  rcases lt_trichotomy (Fast.zone vr.1 o) k with h|h|h
  · exact (t.not_ge ((v.partition.mono h b.le).trans e)).elim
  · exact h
  exact (w.not_ge ((v.partition.mono h l.le).trans g)).elim

theorem cut_get (h : k ≤ r.1.2.2) : cut (cuts r) k = endAt r k := by
  exact congrArg Prod.snd (tab_in (0,0) (fun k => (0,endAt r k))
    (show k < r.1.2.2+1 from Nat.lt_succ_of_le h))

theorem get_entry (h : o < count r) :
    (locked (translate r)).2.1 o = entry r o :=
  (read_entry (z:=translate r) h).trans (tab_in _ _ h)

theorem get_signal (h : k < r.1.2.2) (f : i < r.2.1) :
    signal (locked (translate r)) k i = track r k i :=
  (read_signal (z:=translate r) h f).trans (Flat.read _ _ h f)

end

/-! Record coordinates are shifted by the first cut of the chosen interval. -/
section
variable {r : Request F}

section

theorem get_peak (h : o < count r) :
    ((packet r).2.1.2 o).1 = r.2.2.2 (Fast.peak r.1.1.1 (base r+o)) := by
  change ((locked (translate r)).2.1 o).1 = _
  rw [get_entry h]
  rfl

theorem get_base (h : o < count r) :
    ((packet r).2.1.2 o).2.2.1 = (r.1.1.1.flags (base r+o)).2.2.1 := by
  change ((locked (translate r)).2.1 o).2.1 = _
  rw [get_entry h]
  rfl

theorem get_len (h : o < count r) :
    ((packet r).2.1.2 o).2.2.2.1 = (r.1.1.1.flags (base r+o)).2.2.2.1 := by
  change ((locked (translate r)).2.1 o).2.2.1 = _
  rw [get_entry h]
  rfl

namespace Valid
variable (v : Valid r)
include v

theorem index (b : k ≤ r.1.2.2) : r.1.2.1+k ≤ r.1.1.2.1.1 :=
  (Nat.add_le_add_left b _).trans v.room

theorem lower (b : k ≤ r.1.2.2) : base r ≤ cut r.1.1.2.1 (r.1.2.1+k) :=
  v.good.partition.mono (Nat.le_add_right _ _) (v.index b)

theorem room_at (h : o < count r) : base r+o < r.1.1.1.count := by
  apply lt_of_lt_of_le _ (v.good.partition.upper v.room)
  change base r+o < stop r
  unfold count at h
  omega

theorem bounds (b : k < r.1.2.2) (e : cut (cuts r) k ≤ o)
    (w : o < cut (cuts r) (k+1)) :
    cut r.1.1.2.1 (r.1.2.1+k) ≤ base r+o ∧ base r+o < cut r.1.1.2.1 (r.1.2.1+k+1) := by
  rw [cut_get b.le,endAt] at e
  rw [cut_get b,endAt,Nat.add_succ,Nat.succ_eq_add_one] at w
  exact ⟨by omega,by omega⟩

theorem at_block (b : k < r.1.2.2) (e : cut (cuts r) k ≤ o)
    (w : o < cut (cuts r) (k+1)) :
    (entry r o).2.2.2 = k := by
  have j := v.bounds b e w
  unfold entry
  rw [locate v.good (v.index b) j.1 j.2]
  exact Nat.add_sub_cancel_left _ _

theorem tip_at (b : k < r.1.2.2) :
    base r + Runs.tip (cuts r) k = Runs.tip r.1.1.2.1 (r.1.2.1+k) := by
  unfold Runs.tip
  rw [cut_get b,endAt,Nat.add_succ,Nat.succ_eq_add_one]
  have l := v.lower b.le
  have u := v.good.partition.step (r.1.2.1+k) (v.index b)
  omega

end Valid

end

/-! A selected block remains nonempty and its translated pivot remains constant. -/
namespace Valid
variable (v : Valid r)

include v

theorem source (b : k < r.1.2.2) :
    r.1.2.1 + k < r.1.1.2.1.1 := v.index b

theorem blocks :
    Runs.Blocks (count r) (fun o => ((packet r).2.1.2 o).1) (cuts r) := by
  have l : cut (cuts r) (cuts r).1 = count r := cut_get le_rfl
  have e (k) (b : k < r.1.2.2) : cut (cuts r) k < cut (cuts r) (k+1) := by
    rw [cut_get b.le,cut_get b,endAt,endAt,Nat.add_succ,Nat.succ_eq_add_one]
    have z := v.lower b.le
    have t := v.good.partition.step _ (v.source b)
    omega
  refine ⟨?_,l,e,?_⟩
  · rw [cut_get (Nat.zero_le _),endAt,Nat.add_zero,base,Nat.sub_self]
  intro k b o h t
  have j := v.bounds b h t
  have c : cut (cuts r) (k+1) ≤ count r := by
    rw [cut_get b,endAt]
    exact Nat.sub_le_sub_right (v.good.partition.mono
      (Nat.add_le_add_left (show k+1 ≤ r.1.2.2 from b) _) v.room) _
  have y : Runs.tip (cuts r) k < count r :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) t) (by decide)) c
  rw [get_peak (t.trans_le c),get_peak y,v.tip_at b,
    v.good.partition.same _ (v.source b) _ j.1 j.2]

theorem height (b : k < r.1.2.2) (i : ℕ) :
    cut (cuts r) k ≤ (track r k i).1 ∧ (track r k i).1 ≤ cut (cuts r) (k+1) := by
  by_cases t : r.2.2.1 i < r.1.1.1.width
  · obtain ⟨s,u⟩ := v.good.inside _ (v.source b) _ t
    rw [cut_get b.le,cut_get b,endAt,endAt,Nat.add_succ,Nat.succ_eq_add_one]
    simp only [track,ite_eq_left t]
    exact ⟨Nat.sub_le_sub_right s _,Nat.sub_le_sub_right u _⟩
  have e := (v.blocks.step k b).le
  simp only [track,ite_eq_right t,← cut_get b,e,le_refl,and_self]

end Valid

end

end

end NR53.Repair.Actual.Forest.Relay
