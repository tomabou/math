import NR53.CountIndexPath
import NR53.CountIndexPrefix
import NR53.CountIndexDescent

/-! Unit-cost implementation of count queries, insertion level selection and binary capacities. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset

section
variable {S T U V : Finset ℕ} {a b c d e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}

theorem track_fixed {Y : Type} {initial : X → Y} (step : X → ℕ → Y → Y)
    (h : Budget T₀) (f : Fixed F initial) (n : Fixed F h₀)
    (m : ∀ i, (h₀ (e₀ i):ℝ) ≤ T₀ i)
    (u : Fixed F (fun y : (X × ℕ) × Y => step y.1.1 y.1.2 y.2)) :
    Paid F e₀ (fun i => scan (initial (e₀ i)) (step (e₀ i)) (h₀ (e₀ i))) T₀ := by
  let s := fun i => scan (initial (e₀ i)) (step (e₀ i))
  refine Paid.loop (s:=s) h (U:=fun _ => 1) (fun _ => le_rfl) 1
    (fun i => by simpa using m i) (n.paid e₀ h) (f.paid e₀ h) ?_
  exact u.paid (fun j : Tick (fun i => h₀ (e₀ i)) =>
    ((e₀ j.1,j.2.val),s j.1 j.2.val)) (fun _ => le_rfl)

theorem paid_power (b : Fixed F h₀) (h : Budget T₀)
    (m : ∀ i, (h₀ (e₀ i):ℝ) ≤ T₀ i) :
    Paid F e₀ (fun i => (2:ℕ)^h₀ (e₀ i)) T₀ := by
  have e (k : ℕ) : scan 1 (fun _ y => 2*y) k = (2:ℕ)^k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [scan,pow_succ',ih]
  simp_rw [← e]
  exact track_fixed (fun _ _ y => 2*y) h (.num 1) b m ((Fixed.num 2).times Fixed.right)

theorem paid_ladder (b : Fixed F B₀) (a : Fixed F a₀) (z : Fixed F h₀)
    (h : Budget T₀) (m : ∀ i, (h₀ (e₀ i):ℝ) ≤ T₀ i) :
    Paid F e₀ (fun i => ladder (B₀ (e₀ i)) (a₀ (e₀ i)) (h₀ (e₀ i))) T₀ := by
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × Lane)
  have q := v.fst.fst
  have l := ((q.seq b).get v.fst.snd).get ((q.seq a).quot v.snd.snd.snd)
  have t := (Fixed.num 2).times v.snd.snd.snd
  have k := (((Fixed.num 3).times v.snd.snd.fst).inc (.num 1)).quot (.num 2)
  refine track_fixed (fun x => ascend (B₀ x) (a₀ x)) h
    (((Fixed.num 0).pair (.num 1)).pair ((Fixed.num 1).pair (.num 1))) z m ?_
  exact (Fixed.by_test (l.snd.snd.fst.lt v.snd.snd.fst) v.snd.fst
    ((v.fst.snd.inc (.num 1)).pair t)).pair (k.pair t)

/-! Read a prefix count or select an occupied address using only the maintained handles. Cost includes the loop and each cell read. -/
theorem paid_prefix (b : Fixed F B₀) (a : Fixed F a₀) (z : Fixed F h₀)
    (h : Budget T₀) (m : ∀ i, (h₀ (e₀ i):ℝ) ≤ T₀ i) :
    Paid F e₀ (fun i => prefixAt (B₀ (e₀ i)) (h₀ (e₀ i)) (a₀ (e₀ i))) T₀ := by
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × ℕ × ℕ)
  have w := v.snd.fst
  have l := (((v.fst.fst.seq b).get v.fst.snd).get (w.dec (.num 1))).snd.snd.fst
  have g := (w.quot (.num 2)).pair (Fixed.by_test
    ((w.rem (.num 2)).eq (.num 0)) v.snd.snd (l.inc v.snd.snd))
  exact (track_fixed (fun x => addSide (B₀ x)) h (a.pair (.num 0)) z m g).snd

theorem paid_select (b : Fixed F B₀) (z : Fixed F h₀) (u : Fixed F i₀) (a : Fixed F j₀)
    (h : Budget T₀) (m : ∀ i, (h₀ (e₀ i):ℝ) ≤ T₀ i) :
    Paid F e₀ (fun i => selectAt (B₀ (e₀ i)) (h₀ (e₀ i)) (i₀ (e₀ i)) (j₀ (e₀ i))) T₀ := by
  have v := Fixed.var (F:=F) (X:=(X × ℕ) × Node)
  have w := v.snd.fst.dec (.num 1)
  have i := (Fixed.num 2).times v.snd.snd.fst
  have s := (((v.fst.fst.seq b).get w).get i).snd.snd.fst
  have j := v.snd.snd.snd
  have g := Fixed.by_test (j.lt s) (w.pair (i.pair j))
    (w.pair ((i.inc (.num 1)).pair (j.dec s)))
  exact (track_fixed (fun x _ => down (B₀ x)) h (z.pair (u.pair a)) z m g).snd.fst

/-! Local ordinal changes for inserting one handle. No assumption is made about the surrounding gap lengths. -/
section
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)

def shift (k j : ℕ) := if j < k then j else j+1

theorem shift_lt (k : ℕ) (l : j < n) : shift k j < n+1 := by
  unfold shift
  split <;> omega

theorem shift_ne (k j : ℕ) : shift k j ≠ k := by
  unfold shift
  split <;> omega

theorem shift_mono (k : ℕ) : StrictMono (shift k) := by
  intro a b e
  unfold shift
  split_ifs <;> omega

theorem before_le_card (S : Finset ℕ) (a : ℕ) : before S a ≤ #S :=
  card_le_card (filter_subset ..)

theorem before_mono (S : Finset ℕ) (l : a ≤ b) : before S a ≤ before S b :=
  card_le_card (fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans_le l⟩)

theorem before_le_iff (m : a ∈ S) : before S a < before S b ↔ a < b :=
  ⟨fun e => lt_of_not_ge fun h => e.not_ge (before_mono S h),before_strict m⟩

theorem lt_idx (l : idx a h < idx b h) : a < b :=
  lt_of_not_ge fun e => l.not_ge (idx_mono h e)

/-! The physical destination of each old entry and the new slot immediately before a requested cut. -/
def spread (S : Finset ℕ) (a h : ℕ) :=
  place h (idx a h) (#(strip S a h)+1)
def cut (S : Finset ℕ) (a h : ℕ) := before (strip S a h) a
def fresh (S : Finset ℕ) (a h : ℕ) := spread S a h (cut S a h)
def move (S : Finset ℕ) (a h b : ℕ) :=
  if idx b h = idx a h then spread S a h (shift (cut S a h) (before (strip S a h) b))
  else b

theorem cut_le (S : Finset ℕ) (a h : ℕ) : cut S a h ≤ #(strip S a h) :=
  before_le_card ..

theorem spread_mem (e : j < #(strip S a h)+1) : spread S a h j ∈ renewed S a h :=
  mem_image.mpr ⟨j,mem_range.mpr e,rfl⟩

theorem fresh_mem (S : Finset ℕ) (a h : ℕ) : fresh S a h ∈ refile S a h :=
  mem_union_right _ (spread_mem (Nat.lt_succ_of_le (cut_le ..)))

theorem fresh_idx (S : Finset ℕ) (a h : ℕ) : idx (fresh S a h) h = idx a h :=
  restored_idx (spread_mem (Nat.lt_succ_of_le (cut_le ..)))

theorem move_local (e : b ∈ strip S a h) :
    move S a h b = spread S a h (shift (cut S a h) (before (strip S a h) b)) :=
  ite_eq_left (mem_block.mp e).2

theorem move_idx (e : b ∈ S) (a h : ℕ) : idx (move S a h b) h = idx b h := by
  by_cases u : idx b h = idx a h
  · have v : b ∈ strip S a h := mem_block.mpr ⟨e,u⟩
    rw [move_local v,u]
    exact restored_idx (spread_mem (shift_lt _ (before_lt v)))
  rw [move,ite_eq_right u]

theorem move_mem (e : b ∈ S) (a h : ℕ) : move S a h b ∈ refile S a h := by
  by_cases u : idx b h = idx a h
  · have v : b ∈ strip S a h := mem_block.mpr ⟨e,u⟩
    rw [move_local v]
    exact mem_union_right _ (spread_mem (shift_lt _ (before_lt v)))
  rw [move,ite_eq_right u]
  exact mem_union_left _ (kept_iff.mpr ⟨e,u⟩)

theorem spread_strict (l : #(strip S a h) < limit h) : StrictMono (spread S a h) :=
  place_strict (Nat.succ_pos _) (l.trans_le (limit_le h)) _

/-! Reassignment preserves all old comparisons and inserts the new key at exactly the requested cut. -/
theorem move_mono (l : #(strip S a h) < limit h) : StrictMonoOn (move S a h) S := by
  intro b u c v e
  rcases (idx_mono h e.le).eq_or_lt with d|d
  · by_cases y : idx c h = idx a h
    · have ub : b ∈ strip S a h := mem_block.mpr ⟨u,d.trans y⟩
      have vc : c ∈ strip S a h := mem_block.mpr ⟨v,y⟩
      rw [move_local ub,move_local vc]
      exact spread_strict l (shift_mono _ (before_strict ub e))
    rw [move,move,d,ite_eq_right y,ite_eq_right y]
    exact e
  exact lt_idx (h:=h) (by rw [move_idx u,move_idx v];exact d)

theorem move_fresh (l : #(strip S a h) < limit h) (u : b ∈ S) :
    move S a h b ≠ fresh S a h := by
  intro t
  have d : idx b h = idx a h := by rw [← move_idx u a h,t,fresh_idx]
  rw [move,ite_eq_left d,fresh] at t
  exact shift_ne _ _ ((spread_strict l).injective t)

theorem move_before (l : #(strip S a h) < limit h) (u : b ∈ S) :
    move S a h b < fresh S a h ↔ b < a := by
  rcases lt_trichotomy (idx b h) (idx a h) with d|d|d
  · exact iff_of_true (lt_idx (h:=h) (by rw [move_idx u,fresh_idx];exact d)) (lt_idx d)
  · have v : b ∈ strip S a h := mem_block.mpr ⟨u,d⟩
    rw [move_local v,fresh,(spread_strict l).lt_iff_lt,← before_le_iff v]
    unfold cut shift
    split <;> omega
  exact iff_of_false (lt_idx (h:=h) (by rw [move_idx u,fresh_idx];exact d :
    idx (fresh S a h) h < idx (move S a h b) h)).not_gt (lt_idx d).not_gt

/-! A relocation plan is built once and reused by the forward and inverse maps and the Boolean subindices. -/
abbrev Plan := (Board × ℕ) × (ℕ × ℕ) × (ℕ × ℕ) × ℕ × ℕ
def plan (B : Board) (H a : ℕ) : Plan :=
  let y := ladder B a H
  let i := a/y.1.2
  ((B,y.2.2),y.1,(i,size (B y.1.1 i)),prefixAt B y.1.1 a,H)
def Plan.capacity (p : Plan) := p.1.2
def Plan.length (p : Plan) := p.2.2.1.2
def Plan.origin (p : Plan) (j : ℕ) :=
  selectAt p.1.1 p.2.1.1 p.2.2.1.1 j
def Plan.slot (p : Plan) (j : ℕ) :=
  let k := if j = p.length then p.2.2.2.1 else shift p.2.2.2.1 j
  p.2.2.1.1*p.2.1.2 + k*p.2.1.2/(p.length+1)
def Plan.Valid (p : Plan) (H : ℕ) (S : Finset ℕ) (a h : ℕ) :=
  ∃ B, Counts H S B ∧ a < 2^H ∧ Choice S a H h ∧
    p = ((B,2^H),(h,2^h),(idx a h,#(strip S a h)),cut S a h,H)
theorem Counts.plan (c : Counts H S B) (l : #S < limit H) (u : a < 2^H) :
    (OrderTree.plan B H a).Valid H S a (ladder B a H).1.1 := by
  obtain ⟨q,x,t,_⟩ := c.path a le_rfl
  refine ⟨B,c,u,c.pick _ l,?_⟩
  unfold OrderTree.plan
  dsimp only
  rw [q,x,c _ t,c.prefix a t]
  exact Prod.ext rfl (Prod.ext (Prod.ext rfl x) rfl)

end

end

/-! A source is selected by order statistic. Every destination is computed in a constant number of scalar steps. -/
section
variable {S T U V : Finset ℕ} {a b c e f g h i j k l m n p q r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)

namespace Plan.Valid
variable {P : Plan} (d : P.Valid H S a h)

section

include d

theorem room : #(strip S a h) < limit h := by
  obtain ⟨_,_,_,q,_⟩ := d
  exact q.enough

theorem len : P.length = #(strip S a h) := by obtain ⟨_,_,_,_,rfl⟩ := d;rfl
theorem cap : P.capacity = 2^H := by obtain ⟨_,_,_,_,rfl⟩ := d;rfl

theorem old (r : j < P.length) :
    P.origin j = pointAt (strip S a h) 0 j := by
  rw [d.len] at r
  obtain ⟨B,c,_,l,rfl⟩ := d
  exact c.select l.bound r

theorem old_mem (r : j < P.length) : P.origin j ∈ strip S a h := by
  rw [d.old r]
  exact point_mem _ (r.trans_eq d.len)

theorem new (r : j < P.length) :
    P.slot j = move S a h (P.origin j) := by
  rw [move_local (d.old_mem r),d.old r,before_at _ (r.trans_eq d.len),slot,ite_eq_right r.ne]
  obtain ⟨_,_,_,_,rfl⟩ := d
  rfl

theorem extra : P.slot P.length = fresh S a h := by
  rw [slot,ite_eq_left rfl]
  obtain ⟨_,_,_,_,rfl⟩ := d
  rfl

theorem in_strip (m : b ∈ strip S a h) : ∃ j < P.length, P.origin j = b := by
  obtain ⟨j,t,y⟩ := point_present 0 m
  rw [← d.len] at t
  exact ⟨j,t,(d.old t).trans y⟩

theorem old_strict (l : i < j) (r : j < P.length) : P.origin i < P.origin j := by
  rw [d.old r,d.old (l.trans r)]
  exact point_strict _ l (r.trans_eq d.len)

end

/-! Transferring a block writes each target once. The update touches no address outside that block. -/
section

include d

theorem origin_set : (range P.length).image P.origin = strip S a h := by
  ext b
  simp only [mem_image,mem_range]
  exact ⟨fun ⟨j,l,e⟩ => e ▸ d.old_mem l,d.in_strip⟩

theorem slot_idx (r : j ≤ P.length) : idx (P.slot j) h = idx a h := by
  rcases r.eq_or_lt with e|e
  · rw [e,d.extra,fresh_idx]
  obtain ⟨m,v⟩ := mem_block.mp (d.old_mem e)
  rw [d.new e,move_idx m,v]

theorem slot_lt (l : i < j) (r : j < P.length) : P.slot i < P.slot j := by
  have t := l.trans r
  rw [d.new t,d.new r]
  exact move_mono d.room (mem_block.mp (d.old_mem t)).1
    (mem_block.mp (d.old_mem r)).1 (d.old_strict l r)

theorem slot_ne (l : i < j) (r : j ≤ P.length) : P.slot i ≠ P.slot j := by
  rcases r.eq_or_lt with e|e
  · subst j
    rw [d.new l,d.extra]
    exact move_fresh d.room (mem_block.mp (d.old_mem l)).1
  exact (d.slot_lt l e).ne

theorem slot_inj : Set.InjOn P.slot (range (P.length+1)) := by
  intro i m j n e
  rcases lt_trichotomy i j with l|l|l
  · exact (d.slot_ne l (Nat.le_of_lt_succ (mem_range.mp n)) e).elim
  · exact l
  exact (d.slot_ne l (Nat.le_of_lt_succ (mem_range.mp m)) e.symm).elim

theorem slot_small (m : j ≤ P.length) : P.slot j < 2^H := by
  have y := d.slot_idx m
  obtain ⟨_,_,z,l,_⟩ := d
  have w := (parent_idx l.bound y).trans (above_root z le_rfl)
  simpa [base] using (idx_iff.mp w).2

end

end Plan.Valid

/-! Plan construction from counts and the old position. Selection reads the original order even if an earlier entry has already been moved. -/
section
variable {P : Plan} {p₀ : X → Plan}

theorem fixed_length (p : Fixed F p₀) : Fixed F (fun x => (p₀ x).length) :=
  p.snd.snd.fst.snd

theorem fixed_slot (p : Fixed F p₀) (j : Fixed F j₀) :
    Fixed F (fun x => (p₀ x).slot (j₀ x)) := by
  have n := fixed_length p
  have c := p.snd.snd.snd.fst
  have s := Fixed.by_test (j.lt c) j (j.inc (.num 1))
  have y := Fixed.by_test (j.eq n) c s
  have w := p.snd.fst.snd
  exact (p.snd.snd.fst.fst.times w).inc ((y.times w).quot (n.inc (.num 1)))

theorem paid_origin (p : Fixed F p₀) (j : Fixed F j₀)
    (h : Budget T₀) (m : ∀ i, ((p₀ (e₀ i)).2.1.1:ℝ) ≤ T₀ i) :
    Paid F e₀ (fun i => (p₀ (e₀ i)).origin (j₀ (e₀ i))) T₀ :=
  paid_select p.fst.fst p.snd.fst.fst p.snd.snd.fst.fst j h m

theorem paid_plan (b : Fixed F B₀) (a : Fixed F a₀) (z : Fixed F h₀)
    (h : Budget T₀) (m : ∀ i, (h₀ (e₀ i):ℝ) ≤ T₀ i) :
    Paid F e₀ (fun i => plan (B₀ (e₀ i)) (h₀ (e₀ i)) (a₀ (e₀ i))) T₀ := by
  have l := paid_ladder b a z h m
  have q := (Fixed.var (F:=F) (X:=X × Lane))
  have u := (q.fst.seq a).quot q.snd.fst.snd
  have v := (((q.fst.seq b).get q.snd.fst.fst).get u).snd.snd.fst
  let r := fun i => (e₀ i,ladder (B₀ (e₀ i)) (a₀ (e₀ i)) (h₀ (e₀ i)))
  have d (i : I) : ((r i).2.1.1:ℝ) ≤ T₀ i := by
    apply le_trans _ (m i)
    apply Nat.cast_le.mpr
    suffices ∀ (k : ℕ), (ladder (B₀ (e₀ i)) (a₀ (e₀ i)) k).1.1 ≤ k from this _
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      unfold ladder at *
      rw [scan,ascend]
      split <;> simp only <;> omega
  have p := paid_prefix (q.fst.seq b) (q.fst.seq a) q.snd.fst.fst h d
  have j := Paid.input (a:=r) (F:=F) (T:=T₀)
  exact (Paid.input.pair l).seq ((((q.fst.seq b).paid r h).pair
    j.snd.snd.snd).pair (j.snd.fst.pair (((u.pair v).paid r h).pair
    (p.pair ((q.fst.seq z).paid r h)))))

end

end

end NR53.OrderTree
