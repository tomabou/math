import NR53.WideLabEvent
import NR53.WideLabOverlap
import NR53.WideLabSurvey

/-! An axis starts a new block when it becomes hot, changes pivot, or receives a nonzero shear. The first entry keeps the previous pivot. All later entries have zero coefficient and share a row of timestamps. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Archive.Wide
open Finset Phys.Uncut
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
variable {i j k l n t σ : ℕ} {G G₀ Z : Mem (Pile F)}
variable {u m h : ℕ} {q : Times} {z : Mem (Data F)} {g g₀ g' : Pile F}
  {p : Path F} {a : Rows F}

section

abbrev Block (F : Type) := (ℕ × ℕ) × (ℕ × ℕ) × F × ℕ

def leading (w : Foot F) (b : Block F) (q : Times) :=
  longer w.1 (atTime q 0 - b.2.1.1)

def initialSum (w : Foot F) (i : ℕ) (b : Block F) (q : Times) :=
  increase w.2 i b.1.1 (leading w b q) b.2.2.1

def elapsedSum (w : Foot F) (i : ℕ) (b : Block F) (q : Times) (k : ℕ) :=
  increase (initialSum w i b q) i b.1.2 (atTime q k - atTime q 0) 0

def key (b : Block F) (k : ℕ) := if k = 0 then b.1.1 else b.1.2
def value (b : Block F) (k : ℕ) := if k = 0 then b.2.2.1 else 0

def writeCell (w : Foot F) (i : ℕ) (b : Block F) (q : Times) (k : ℕ) : Slot F :=
  ((if k = 0 then leading w b q else atTime q k - atTime q (k-1)),
    key b k,value b k,(q.2 k).2,elapsedSum w i b q k)

def visibleLength (w : Foot F) (b : Block F) (q : Times) (t : ℕ) :=
  if q.1 = 0 then longer w.1 (t-b.2.1.1) else t - atTime q (q.1-1)

def materialize (g : Pile F) (i : ℕ) (b : Block F) (q : Times)
    (z : Mem (Data F)) (t : ℕ) : Pile F :=
  (visibleLength (foot g) b q t,g.2.1+q.1,fun k =>
    if g.2.1 ≤ k ∧ k < g.2.1+q.1 then
      load z (writeCell (foot g) i b q (k-g.2.1))
    else g.2.2 k)

def peek (g : Pile F) (i : ℕ) (b : Block F) (q : Times)
    (z : Mem (Data F)) (t : ℕ) : Pile F :=
  (visibleLength (foot g) b q t,g.2.1+q.1,
    if q.1 = 0 then g.2.2 else store g.2.2 (g.2.1+q.1-1)
      (load z (writeCell (foot g) i b q (q.1-1))))

variable {b : Block F}

theorem materialize_empty (e : q.1 = 0) (t : ℕ) :
    materialize g i b q z t = g.resize (longer g.1 (t-b.2.1.1)) := by
  refine Prod.ext (ite_eq_left e) (Prod.ext (by change g.2.1+q.1 = _;rw [e,Nat.add_zero];rfl) ?_)
  funext k
  exact ite_eq_right (by omega)

theorem materialize_begin (e : q.1 = 0) (l : t = b.2.1.1) :
    materialize g i b q z t = g := by
  rw [materialize_empty e,l,Nat.sub_self]
  have p : longer g.1 0 = g.1 := by simp [longer];exact Eq.symm
  rw [p];rfl

theorem cell_at (g : Pile F) (i : ℕ) (b : Block F) (e : k < q.1) (z : Mem (Data F)) (t : ℕ) :
    (materialize g i b q z t).2.2 (g.2.1+k) = load z (writeCell (foot g) i b q k) := by
  simp only [materialize,ite_eq_left (And.intro (Nat.le_add_right g.2.1 k)
    (Nat.add_lt_add_left e g.2.1)),Nat.add_sub_cancel_left]

theorem peek_header (w : Header g' g) (i : ℕ) (b : Block F) (q : Times)
    (z : Mem (Data F)) (t : ℕ) :
    Header (peek g' i b q z t) (materialize g i b q z t) := by
  refine ⟨congrArg (fun a => visibleLength a b q t) w.base_eq,
    congrArg (· + q.1) w.height,?_⟩
  by_cases e : q.1 = 0
  · rw [materialize_empty e]
    simp only [peek,e,Nat.add_zero,ite_true,Pile.resize]
    exact w.last
  simp only [peek,ite_eq_right e,store,ite_true,w.base_eq]
  change _ = (materialize g i b q z t).2.2 (g.2.1+q.1-1)
  rw [show g.2.1+q.1-1 = g.2.1+(q.1-1) by omega,cell_at g i b (show q.1-1 < q.1 by omega)]

end

/-! Advancing the shared clock implements either a resize or a genuine push. Fresh cells and untouched addresses are accounted for in the same transition. -/
section
variable {b : Block F} {w : Foot F}

theorem zero_increase (u : Summary F) (i j : ℕ) : increase u i j 0 0 = u := by
  simp [increase]

theorem visible_step (e : Earlier q t) (l : b.2.1.1 ≤ t) (u : ℕ) :
    visibleLength w b q (t+u) = longer (visibleLength w b q t) u := by
  by_cases v : q.1 = 0
  · rw [visibleLength,visibleLength,ite_eq_left v,ite_eq_left v]
    by_cases p : w.1 = 0
    · simp [longer,p]
    rw [longer,longer,longer,ite_eq_right p,ite_eq_right p,ite_eq_right (by omega)]
    omega
  have a := e.bound (q.1-1) (by omega)
  simp only [visibleLength,ite_eq_right v,longer,ite_eq_right (Nat.sub_pos_of_lt a).ne']
  omega

theorem materialize_step (e : Earlier q t) (l : b.2.1.1 ≤ t) (u : ℕ) :
    materialize g i b q z (t+u) =
      (materialize g i b q z t).resize (longer (materialize g i b q z t).1 u) :=
  Prod.ext (visible_step e l u) rfl

theorem write_prior (e : k < q.1) (i t σ : ℕ) :
    writeCell w i b (snoc q (t,σ)) k = writeCell w i b q k := by
  have r : 0 < q.1 := by omega
  simp only [writeCell,elapsedSum,initialSum,leading,before_prior e,before_prior r,
    before_prior (show k-1 < q.1 by omega),snoc_prior _ e]

theorem write_len (w : Foot F) (b : Block F) (q : Times) (i t σ : ℕ) :
    (writeCell w i b (snoc q (t,σ)) q.1).1 = visibleLength w b q t := by
  simp only [writeCell,visibleLength,before_push,leading]
  split
  next e => rw [← e,before_push]
  next e => rw [before_prior (show q.1-1 < q.1 by omega)]

theorem write_sum (g : Pile F) (i : ℕ) (b : Block F) (e : Earlier q t)
    (z : Mem (Data F)) (σ : ℕ) :
    (materialize g i b q z t).accumulate i (key b q.1) (value b q.1) =
      elapsedSum (foot g) i b (snoc q (t,σ)) q.1 := by
  change increase (Pile.prefixAt (materialize g i b q z t) (g.2.1+q.1))
    i (key b q.1) (visibleLength (foot g) b q t) (value b q.1) = _
  by_cases l : q.1 = 0
  · rw [materialize_empty l]
    simp only [l,Nat.add_zero,key,value,visibleLength,ite_true,elapsedSum,initialSum,
      leading,Nat.sub_self,zero_increase]
    rw [show atTime (snoc q (t,σ)) 0 = t by rw [← l,before_push]]
    rfl
  have u : q.1-1 < q.1 := by omega
  have j := e.bound _ u
  have p := e.first _ u
  rw [Pile.prefixAt,ite_eq_right (show g.2.1+q.1 ≠ 0 by omega),
    show g.2.1+q.1-1 = g.2.1+(q.1-1) by omega,cell_at g i b u]
  simp only [load,writeCell,elapsedSum,initialSum,leading,before_push,
    before_prior (show 0 < q.1 by omega),key,value,ite_eq_right l,visibleLength,
    increase_add,add_zero,show atTime q (q.1-1)-atTime q 0+(t-atTime q (q.1-1)) =
      t-atTime q 0 by omega]

theorem written (g : Pile F) (i : ℕ) (b : Block F) (e : Earlier q t)
    (z : Mem (Data F)) (σ : ℕ) :
    load z (writeCell (foot g) i b (snoc q (t,σ)) q.1) =
      ((materialize g i b q z t).1,key b q.1,value b q.1,z σ,
       (materialize g i b q z t).accumulate i (key b q.1) (value b q.1)) := by
  rw [write_sum g i b e,load,write_len]
  simp only [writeCell,snoc_get]
  rfl

theorem materialize_push (g : Pile F) (i : ℕ) (b : Block F) (e : Earlier q t)
    (z : Mem (Data F)) (σ u : ℕ) :
    materialize g i b (snoc q (t,σ)) z (t+u) =
      (materialize g i b q z t).add u (key b q.1) (value b q.1) (z σ) i := by
  have l : visibleLength (foot g) b (snoc q (t,σ)) (t+u) = u := by
    rw [visibleLength,show (snoc q (t,σ)).1 = q.1+1 from rfl]
    simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel,before_push,Nat.add_sub_cancel_left]
  refine Prod.ext l (Prod.ext (Nat.add_assoc g.2.1 q.1 1).symm ?_)
  funext k
  by_cases a : k = g.2.1+q.1
  · subst k
    rw [cell_at g i b (show q.1 < (snoc q (t,σ)).1 from Nat.lt_succ_self _),written g i b e]
    change _ = store _ (g.2.1+q.1) _ (g.2.1+q.1)
    exact (store_same ..).symm
  simp only [Pile.add,materialize,store,ite_eq_right a,show (snoc q (t,σ)).1 = q.1+1 from rfl]
  split_ifs
  · rw [write_prior (show k-g.2.1 < q.1 by omega)]
  · omega
  · omega
  · rfl

end

/-! The first saved value has a private coefficient and uses a single clock slot. The remaining cells share a contiguous portion of the owner's row. -/
section

def coefficient (b : Block F) : Region :=
  (b.2.2.2,(singleValue b.2.2.1).1)

def single (w : Foot F) (b : Block F) (q : Times) : Entry F :=
  ((leading w b q,w.2),b.1.1,((q.2 0).2,1),coefficient b)

def shared (w : Foot F) (i : ℕ) (b : Block F) (q : Times) (r : ℕ) : Entry F :=
  ((0,initialSum w i b q),b.1.2,(r,q.1),(0,0))

def gather (g : Pile F) (i : ℕ) (b : Block F) (q : Times) (r : ℕ) (p : Path F) :=
  if q.1 = 0 then p else
    tandemPath p g.2.1 (g.2.1+q.1) (single (foot g) b q) (shared (foot g) i b q r)

theorem gather_size (g : Pile F) (i : ℕ) (b : Block F) (q : Times) (r : ℕ) (p : Path F) :
    (gather g i b q r p).1 ≤ p.1+2 := by
  unfold gather
  split
  · exact Nat.le_add_right _ _
  exact le_rfl

variable {b : Block F} {w : Foot F} {r : ℕ}

structure Indexed (a : Rows F) (σ : ℕ) (b : Block F) (q : Times) (r : ℕ) : Prop where
  privateRow : ∀ j < σ, Sees (j,1) a.1 (singleClock j)
  groupRow : Sees (r,q.1) a.1 q
  events : ∀ k < q.1, (q.2 k).2 < σ
  correction : Sees (coefficient b) a.2 (singleValue b.2.2.1)

theorem no_delta (F : Type) [Field F] (n : ℕ) :
    Ordered (empty F) n :=
  ⟨fun i e => (Nat.not_lt_zero i e).elim,fun _ j _ e => (Nat.not_lt_zero j e).elim⟩

theorem first_value (x : F) : pairAt (singleValue x) 0 = (x,x) := by
  rw [singleValue,(no_delta F 0).latest]
  simp [running,empty,nil]

theorem no_value (F : Type) [Field F] (k : ℕ) : pairAt (empty F) k = (0,0) := by
  rw [(no_delta F 0).trailing (Nat.zero_le _)]
  simp [running,empty,nil]

theorem read_single (d : Indexed a σ b q r) (e : 0 < q.1) (i : ℕ) (w : Foot F) :
    Valid a σ (single w b q) 0 ∧
      select a i (single w b q) 0 = writeCell w i b q 0 := by
  have y := d.privateRow _ (d.events _ e)
  have z := (no_delta F 0).updated b.2.2.1
  have u : 0 < (singleClock (q.2 0).2).1 := Nat.zero_lt_succ _
  have f : (singleClock (q.2 0).2).2 0 = (0,(q.2 0).2) := snoc_get _ _
  refine ⟨⟨_,_,y,d.correction,z,u,by rw [f];exact d.events _ e⟩,?_⟩
  simp only [single,select,offset_record y d.correction z u]
  simp only [record,saved,added,atTime,
    f,first_value,Nat.sub_self,Nat.add_zero,writeCell,key,value,ite_true,elapsedSum,
    zero_increase,initialSum]
  have g (v : ℕ) : longer v 0 = v := by simp [longer];exact Eq.symm
  rw [g]

theorem read_shared (d : Indexed a σ b q r) (l : 0 < k) (e : k < q.1)
    (i : ℕ) (w : Foot F) :
    Valid a σ (shared w i b q r) k ∧
      select a i (shared w i b q r) k = writeCell w i b q k := by
  have y : Sees (0,0) a.2 (empty F) :=
    ⟨Nat.zero_le _,rfl,fun j h => (Nat.not_lt_zero j h).elim⟩
  have z := no_delta F q.1
  refine ⟨⟨_,_,d.groupRow,y,z,e,d.events _ e⟩,?_⟩
  simp only [shared,select,offset_record d.groupRow y z e]
  simp only [record,saved,added,
    no_value,longer,ite_true,Nat.zero_add,writeCell,key,value,ite_eq_right l.ne',elapsedSum]

end

/-! Closing a block extends the path by at most two segments, even if the number of physical stack pushes is arbitrarily large. -/
section
variable {b : Block F} {r : ℕ}

theorem fresh_read (d : Indexed a σ b q r) (e : k < q.1) (i : ℕ) (w : Foot F) :
    let v := if k = 0 then single w b q else shared w i b q r
    Valid a σ v k ∧ select a i v k = writeCell w i b q k := by
  dsimp only
  split
  next z => subst k;exact read_single d e i w
  next z => exact read_shared d (Nat.pos_of_ne_zero z) e i w

theorem gather_header (w : Header g' g) (i : ℕ) (b : Block F) (q : Times) (r : ℕ) (p : Path F) :
    gather g' i b q r p = gather g i b q r p := by
  simp only [gather,w.height,w.base_eq]

theorem gathered (d : Indexed a σ b q r) (s : History a z σ h i true p g₀ g)
    (t : ℕ) :
    History a z σ (h+2) i true (gather g i b q r p) g₀ (materialize g i b q z t) := by
  have l := (gather_size g i b q r p).trans (Nat.add_le_add_right s.size _)
  refine ⟨?_,l,by simp,?_⟩
  · by_cases e : q.1 = 0
    · rw [gather,ite_eq_left e,materialize_empty e]
      exact s.sorted
    rw [gather,ite_eq_right e]
    exact sorted_tandem s.sorted (by omega) _ _
  intro k
  by_cases e : q.1 = 0
  · rw [gather,ite_eq_left e,materialize_empty e]
    have u := s.trace k
    cases w : part p k <;> rw [w] at u <;> exact u
  rw [gather,ite_eq_right e,part_tandem s.sorted (by omega)]
  split
  next u =>
    have b₀ : k-g.2.1 < q.1 := by omega
    have v := fresh_read d b₀ i (foot g)
    simp only [show k = g.2.1 ↔ k-g.2.1 = 0 by omega]
    rw [Describes]
    exact ⟨v.1,by rw [v.2];exact ite_eq_left u⟩
  next u =>
    have w : (materialize g i b q z t).2.2 k = g.2.2 k := ite_eq_right u
    have y := s.trace k
    cases v : part p k with
    | none => rw [v] at y;exact w.trans y
    | some x =>
      obtain ⟨j,m⟩ := x
      rw [v,Describes] at y
      exact ⟨y.1,w.trans y.2⟩

end

/-! One pass assigns contiguous regions to the owner clocks. Private singletons use the event number as their address. All references created in the next pass are into these same strict arrays. -/
section
variable {A : Mem (Event F)} {e : Event F}

abbrev Directory (F : Type) := Group (ℕ × ℕ) × Deltas F × Mem (Data F)

def privateClocks (m : ℕ) : Times := (m,tab (0,0) m (fun i => (0,i)))

def arrange (n m : ℕ) (s : Survey F) : Directory F :=
  (joinRows (privateClocks m) s.1.2 n,s.2)

def directory (A : Mem (Event F)) (n m : ℕ) := arrange n m (survey A m)

def dataRows (d : Directory F) : Rows F := (d.1.1,d.2.1)

def origin (d : Directory F) (b : Block F) :=
  (d.1.2 b.1.2).1+b.2.1.2

def partialRow (q : Times) (l : ℕ) := offset (l,q.1-l) q

def segment (s : Survey F) (b : Block F) := partialRow (s.1.2 b.1.2) b.2.1.2

variable {b : Block F}

theorem private_clock (A : Mem (Event F)) (n : ℕ) (h : σ < m) :
    Sees (σ,1) (directory A n m).1.1 (singleClock σ) := by
  have v : Sees (σ,1) (privateClocks m) (singleClock σ) := by
    refine ⟨h,rfl,?_⟩
    intro i l
    change i < 1 at l
    rw [show i = 0 by omega,Nat.add_zero]
    exact (tab_in _ _ h).trans (snoc_get _ _).symm
  exact v.weaken (joined (privateClocks m) (survey A m).1.2 n).2.1

theorem group_clock (A : Mem (Event F)) (h : σ ≤ m) (v : b.1.2 < n)
    (l : b.2.1.2 ≤ ((survey A σ).1.2 b.1.2).1) :
    let q := segment (survey A σ) b
    let d := directory A n m
    Sees (origin d b,q.1) d.1.1 q := by
  let p := b.1.2
  let d := directory A n m
  have r : Sees (d.1.2 p) d.1.1 ((survey A m).1.2 p) :=
    (joined (privateClocks m) (survey A m).1.2 n).2.2 _ v
  have a := clock_prefix A h p
  have w : b.2.1.2 ≤ ((survey A σ).1.2 p).1 := l
  refine ⟨?_,rfl,?_⟩
  · change (d.1.2 p).1 + b.2.1.2 + (((survey A σ).1.2 p).1-b.2.1.2) ≤ d.1.1.1
    rw [Nat.add_assoc,Nat.add_sub_of_le w]
    exact (Nat.add_le_add_left (a.1.trans_eq r.2.1.symm) _).trans r.1
  intro k e
  change k < ((survey A σ).1.2 p).1-b.2.1.2 at e
  have j : b.2.1.2+k < ((survey A σ).1.2 p).1 := by omega
  change d.1.1.2 ((d.1.2 p).1+b.2.1.2+k) = ((survey A σ).1.2 p).2 (b.2.1.2+k)
  rw [Nat.add_assoc,r.2.2 _ (j.trans_le a.1),a.2 _ j]

theorem indexed (e : σ ≤ m) (v : b.1.2 < n)
    (l : b.2.1.2 ≤ ((survey A σ).1.2 b.1.2).1)
    (f : Sees (coefficient b) (survey A m).2.1 (singleValue b.2.2.1)) :
    Indexed (dataRows (directory A n m)) m b (segment (survey A σ) b)
      (origin (directory A n m) b) := by
  refine ⟨fun _ h => private_clock A n h,group_clock A e v l,?_,f⟩
  intro k u
  change k < ((survey A σ).1.2 b.1.2).1-b.2.1.2 at u
  exact (on_time A σ b.1.2 (b.2.1.2+k) (by omega)).trans_le e

theorem directory_size (A : Mem (Event F)) (n m : ℕ) :
    let d := directory A n m
    d.1.1.1 + d.2.1.1 ≤ 2*recordCost A m := by
  obtain ⟨l,r⟩ := survey_space A m n
  simp only [directory,arrange,(joined _ _ _).1,privateClocks]
  omega

end

end NR53.Front.Archive.Wide
