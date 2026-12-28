import GMP.Near.Owners.Price

/-!
# Moving one physical owner to and from the per-list array

The second component of a window is a single spare object. A
successful exchange borrows that object during the local call.
Array identity is restored at every index other than the target.
-/

namespace GMP.Near.Owners.Window

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

abbrev Table := Array Tile × Tile

def fetch (a : Table) (i : ℕ) := a.1[i]?.getD a.2
def put (a : Table) (i : ℕ) (s : Tile) : Table := (a.1.setIfInBounds i s,a.2)

theorem shelf : Cost.Cell Bit Geo.Shelf := by
  have dim : Cost.Cell Bit Geo.Dim :=
    .scalar (.pair .index (.pair .index (.pair .index (.pair .index .index))))
  have tag : Cost.Cell Bit Geo.Tag := .scalar (.pair .index (.pair .index (.pair .index .index)))
  have data : Cost.Cell Bit Geo.Data := .pair dim (.pair (.ref (.scalar .index)) (.ref tag))
  exact .pair (.pair data .sparse) .sparse

theorem cell : Cost.Cell Bit Tile :=
  .pair (.pair .sparse (.pair (.pair (.scalar .index) .sparse)
    (.pair .sparse (.pair shelf shelf)))) .sparse

variable {X R : Type}

abbrev Request (X : Type) := (ℕ × X) × Table
abbrev Act (X R : Type) := X × Tile → Run (Tile × R)

def complete (x : ℕ × Array Tile × Tile × R) :=
  let r := exchangeCell (x.1,x.2.1,x.2.2.1)
  ((r.1,x.2.2.2),r.2)

def work (p : Act X R) (v : Request X) :=
  Cost.bind (exchangeCell (v.1.1,v.2)) fun b =>
  Cost.bind (p (v.1.2,b.2)) fun z => complete (v.1.1,b.1,z)

theorem checkedComplete : Checked Bit (complete (R := R)) := by
  have pre : Move Bit (fun x : ℕ × Array Tile × Tile × R => (x.2.2.2,x.1,x.2.1,x.2.2.1)) :=
    by certify_cost
  exact .output (.input pre (.frame (.exchangeCell cell))) .swap

theorem checked {p : Act X R} (h : Checked Bit (fun x => keep x.1 (p x))) :
    Checked Bit (fun v => keep v.1 (work p v)) := by
  have pre : Move Bit (fun v : Request X => (v.1,v.1.1,v.2)) := by certify_cost
  have z : Move Bit (fun v : (ℕ × X) × Table => ((v.1.1,v.2.1),v.1.2,v.2.2)) := by
    certify_cost
  have y : Move Bit (fun v : (ℕ × Array Tile) × X × Tile × R =>
      ((v.1.1,v.2.1),v.1.1,v.1.2,v.2.2)) := by certify_cost
  exact .pipe (.input pre (.frame (.exchangeCell cell)))
    (.pipe (.input z (.frame h)) (.input y (.frame checkedComplete)))

theorem work_eq (p : Act X R) (a : Table) (i : ℕ) (x : X) (h : i < a.1.size) :
    let y := p (x,fetch a i)
    work p ((i,x),a) = ((put a i y.1.1,y.1.2),y.2+12) := by
  simp [work,Cost.bind,exchangeCell,complete,fetch,put,Array.setIfInBounds,h]
  omega

end GMP.Near.Owners.Window

namespace GMP.Near.Owners.Window

open GMP.Cost Finset

abbrev Predicate := ℕ → Tile → Prop
abbrev Charge := ℕ → Tile → ℕ

structure Valid (n : ℕ) (P : Predicate) (a : Table) : Prop where
  size : a.1.size = n
  holds : ∀ i < n, P i (fetch a i)

def total (n : ℕ) (B : Charge) (a : Table) :=
  ∑ i ∈ range n, B i (fetch a i)

variable {n i j : ℕ} {a : Table} {P Q : Predicate} {B C : Charge}

theorem Valid.mono (h : Valid n P a) (f : ∀ i < n, ∀ s, P i s → Q i s) :
    Valid n Q a := ⟨h.size,fun i hi => f _ hi _ (h.holds i hi)⟩

theorem total_le (n : ℕ) (a : Table) (f : ∀ i s, B i s ≤ C i s) :
    total n B a ≤ total n C a := Finset.sum_le_sum (fun _ _ => f _ _)

theorem fetch_eq (s : Tile) (hi : i < a.1.size) : fetch (put a i s) i = s := by
  simp [put,fetch,Array.setIfInBounds,hi]

theorem fetch_ne (s : Tile) (a : Table) (h : i ≠ j) :
    fetch (put a i s) j = fetch a j := by
  simp [put,fetch,Array.setIfInBounds]
  split_ifs <;> simp [h]

theorem Valid.put (h : Valid n P a) (hi : i < n) {s : Tile} (v : Q i s)
    (keep : ∀ j < n, i ≠ j → ∀ t, P j t → Q j t) : Valid n Q (Window.put a i s) := by
  refine ⟨Array.size_setIfInBounds.trans h.size,?_⟩
  intro j hj
  rcases eq_or_ne i j with rfl|ne
  · rw [fetch_eq s (hi.trans_eq h.size.symm)]
    exact v
  rw [fetch_ne s a ne]
  exact keep _ hj ne _ (h.holds j hj)

theorem charge_replace (old : a.1.size = n) (hi : i < n) (s : Tile)
    (same : ∀ j < n, i ≠ j → C j = B j) :
    total n C (put a i s)+B i (fetch a i) = total n B a+C i s := by
  have split (A : Charge) (v : Table) : total n A v =
      (∑ j ∈ (range n).erase i, A j (fetch v j))+A i (fetch v i) :=
    (sum_erase_add _ _ (mem_range.mpr hi)).symm
  rw [split,split B,fetch_eq _ (hi.trans_eq old.symm)]
  have eq : (∑ j ∈ (range n).erase i, C j (fetch (put a i s) j)) =
      ∑ j ∈ (range n).erase i, B j (fetch a j) := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨ne,lt⟩ := mem_erase.mp hj
    rw [same j (mem_range.mp lt) (Ne.symm ne),fetch_ne s a (Ne.symm ne)]
  rw [eq,Nat.add_right_comm]

end GMP.Near.Owners.Window

/-!
# One owner update, including its contribution to the full cost
-/

namespace GMP.Near.Owners.Window

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {X R : Type} {n i : ℕ} {a : Table} {P Q : Predicate} {B C : Charge}

theorem Valid.work (h : Valid n P a) (hi : i < n) (p : Act X R) (x : X)
    (keep : ∀ j < n, i ≠ j → ∀ t, P j t → Q j t) (same : ∀ j < n, i ≠ j → C j = B j)
    (A : ℕ) (D : R → Prop)
    (step : ∀ t, P i t → let y := p (x,t)
      Q i y.1.1 ∧ D y.1.2 ∧ y.2+C i y.1.1 ≤ B i t+A) :
    let z := Window.work p ((i,x),a)
    Valid n Q z.1.1 ∧ D z.1.2 ∧ z.2+total n C z.1.1 ≤ total n B a+(A+12) := by
  simp only [work_eq p a i x (hi.trans_eq h.size.symm)]
  obtain ⟨ok,found,price⟩ := step _ (h.holds _ hi)
  have eq := charge_replace h.size hi (p (x,fetch a i)).1.1 same
  exact ⟨h.put hi ok keep,found,by omega⟩

abbrev Action (X : Type) := (X × ℕ) × Tile → Run Tile

def withUnit (p : Action X) (x : (X × ℕ) × Tile) : Run (Tile × Unit) :=
  (((p x).1,()),(p x).2)

def step (p : Action X) (i : ℕ) (x : X) (a : Table) :=
  let y := work (withUnit p) ((i,x,i),a)
  (y.1.1,y.2)

theorem checkedStep {p : Action X} (h : Checked Bit (fun v => keep v.1 (p v))) :
    Checked Bit (fun v : ℕ × X × Table => keep v.2.1 (step p v.1 v.2.1 v.2.2)) := by
  have act : Checked Bit (fun v => keep v.1 (withUnit p v)) :=
    .output h (.split .arg (.save .unit (.lit .unit ())))
  have pre : Move Bit (fun v : ℕ × X × Table => ((v.1,v.2.1,v.1),v.2.2)) := by certify_cost
  exact .output (.input pre (checked act)) (.split (.comp .snd .fst) .fst)

def mix {T : Type} (P Q : ℕ → T) (i j : ℕ) := if j < i then Q j else P j

theorem mix_same {T : Type} (P Q : ℕ → T) {i j : ℕ} (ne : i ≠ j) :
    mix P Q (i+1) j = mix P Q i j := by
  unfold mix
  split_ifs <;> first | rfl | omega

theorem full (a : Table) (n : ℕ) (B C : Charge) :
    total n (mix B C n) a = total n C a := by
  apply Finset.sum_congr rfl
  intro j hj
  rw [mix,ite_eq_left (Finset.mem_range.mp hj)]

end GMP.Near.Owners.Window

namespace GMP.Near.Owners.Window

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {X : Type} {n i A : ℕ} {a : Table} {P Q : Predicate} {B C : Charge}
   {p : Action X} {x : X}

def Changes (p : Action X) (n : ℕ) (x : X) (P Q : Predicate) (B C : Charge) (A : ℕ) :=
  ∀ i < n, ∀ t, P i t →
    let y := p ((x,i),t)
    Q i y.1 ∧ y.2+C i y.1 ≤ B i t+A

theorem one (h : Changes p n x P Q B C A) (hi : i < n)
    (v : Valid n (mix P Q i) a) :
    let y := step p i x a
    Valid n (mix P Q (i+1)) y.1 ∧
      y.2+total n (mix B C (i+1)) y.1 ≤ total n (mix B C i) a+(A+12) := by
  have keep : ∀ j < n, i ≠ j → ∀ t, mix P Q i j t → mix P Q (i+1) j t := by
    intro j _ ne
    rw [mix_same P Q ne]
    exact fun _ z => z
  have s := v.work hi (withUnit p) (x,i) keep (B := mix B C i) (C := mix B C (i+1))
    (fun _ _ ne => mix_same B C ne) A (fun _ => True) (by
      intro t ok
      simp only [mix,lt_self_iff_false,ite_false,Nat.lt_succ_self,ite_true,withUnit] at ok ⊢
      exact ⟨(h i hi t ok).1,trivial,(h i hi t ok).2⟩)
  exact ⟨s.1,s.2.2⟩

def sweep (p : Action X) (len : X → ℕ) (z : X × Table) :=
  Cost.loop (len z.1) (fun i => step p i z.1) z.2

theorem checkedSweep {len : X → ℕ} (a : View Bit len)
    (h : Checked Bit (fun v => keep v.1 (p v))) :
    Checked Bit (fun v => keep v.1 (sweep p len v)) :=
  checkedLoop (body := step p) a (checkedStep h)

theorem sweep_valid {len : X → ℕ} (eq : len x = n) (v : Valid n P a)
    (h : Changes p n x P Q B C A) :
    let y := sweep p len (x,a)
    Valid n Q y.1 ∧ y.2+total n C y.1 ≤ total n B a+(n*(A+12+2)+1) := by
  let I := fun i a w => Valid n (mix P Q i) a ∧ total n (mix B C i) a = w
  have mzero {T : Type} (p q : ℕ → T) : mix p q 0 = p := by funext; simp [mix]
  have start : I 0 a (total n B a) := by simpa [I,mzero] using v
  have next (i) (hi : i < n) (z w) (b : I i z w) :
      let y := step p i x z
      ∃ w', I (i+1) y.1 w' ∧ y.2+w' ≤ w+(A+12) := by
    obtain ⟨valid,price⟩ := one h hi b.1
    rw [b.2] at price
    exact ⟨_,⟨valid,rfl⟩,price⟩
  obtain ⟨w,⟨done,rfl⟩,time⟩ := Color.paid_loop (f := fun i => step p i x) I start next
  rw [full _ n B C] at time
  simp only [sweep,eq]
  refine ⟨done.mono ?_,time⟩
  intro i hi
  rw [mix,ite_eq_left hi]
  exact fun _ a => a

end GMP.Near.Owners.Window

/-!
# Allocating the owner array

Owner zero is present even in a graph with no genuine lists. Its
empty chart also provides the spare used for indexed moves.
-/

namespace GMP.Near.Owners.Window

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode GMP.Near.Fixed Finset

abbrev Maker (X : Type) := X × ℕ → Run Tile
variable {X : Type} {n : ℕ} {p : Maker X} {x : X} {len : X → ℕ}

def insert (p : Maker X) (i : ℕ) (x : X) (s : Array Tile) :=
  Cost.bind (p (x,i)) fun t => Cost.appendCell (s,t)

def make (p : Maker X) (n : ℕ) (x : X) :=
  Cost.bind (newArray ()) fun s => loop n (fun i => insert p i x) s

def generate (p : Maker X) (len : X → ℕ) :=
  Fixed.both (fun x => make p (len x) x) (fun x => p (x,0))

theorem checkedGenerate (a : View Bit len) (h : Checked Bit (fun y => keep y (p y))) :
    Checked Bit (fun v => keep v (generate p len v)) := by
  have spare := Checked.output (.input (.save .index (.lit .index 0)) h) (.split .fst .arg)
  have pre : Move Bit (fun v : ℕ × X × Array Tile => (v.2.2,v.2.1,v.1)) := by certify_cost
  have post : Move Bit (fun v : Array Tile × (X × ℕ) × Tile => (v.2.1.1,v.1,v.2.2)) := by
    certify_cost
  have step := Checked.pipe (.output (.input pre (.frame h)) post) (.frame (.appendCell cell))
  have rep := checkedLoop (body := insert p) a step
  have init : Checked Bit (fun x => keep x (make p (len x) x)) :=
    .invoke .unit (.lit .unit ()) (.newArray cell) rep
  exact checkedBoth init spare

theorem loop_make (p : Maker X) (n : ℕ) (x : X) :
    let z := loop n (fun i => insert p i x) #[]
    z.1.size = n ∧ (∀ i < n, z.1[i]? = some (p (x,i)).1) ∧
      z.2 = (∑ i ∈ range n, (p (x,i)).2) + n*7+1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨eq,all,price⟩ := ih
    simp only [loop_succ,insert,Cost.bind,appendCell,Array.size_push,eq,sum_range_succ,
      Nat.succ_mul,price]
    refine ⟨trivial,?_,by omega⟩
    intro i hi
    rw [Array.getElem?_push,eq]
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|lt
    · simp
    simp [lt.ne,all i lt]

theorem generate_spec {P : Predicate} {B : Charge} {T : ℕ → ℕ}
    (eq : len x = n) (pos : 0 < n)
    (h : ∀ i < n, let y := p (x,i)
      P i y.1 ∧ y.2+B i y.1 ≤ T i) :
    let z := generate p len x
    Valid n P z.1 ∧
      z.2+total n B z.1 ≤ (∑ i ∈ range n, T i)+n*7+T 0+7 := by
  obtain ⟨size,all,time⟩ := loop_make p n x
  have size' : (generate p len x).1.1.size = n := by
    simp only [generate,Fixed.both,make,eq,newArray,Cost.bind,ret,size]
  have fetch' (i) (hi : i < n) : fetch (generate p len x).1 i = (p (x,i)).1 := by
    simp only [generate,Fixed.both,make,eq,newArray,Cost.bind,ret,fetch,all i hi,Option.getD_some]
  refine ⟨⟨size',fun i hi => (fetch' i hi).symm ▸ (h i hi).1⟩,?_⟩
  have sum : (∑ i ∈ range n, (p (x,i)).2)+total n B (generate p len x).1 ≤
      ∑ i ∈ range n, T i := by
    rw [total,← Finset.sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [fetch' i (mem_range.mp hi)]
    exact (h i (mem_range.mp hi)).2
  have cost : (generate p len x).2 =
      (∑ i ∈ range n, (p (x,i)).2)+n*7+(p (x,0)).2+7 := by
    simp only [generate,Fixed.both,make,eq,newArray,Cost.bind,ret,time]
    omega
  have spare := (h 0 pos).2
  rw [cost]
  omega

end GMP.Near.Owners.Window
