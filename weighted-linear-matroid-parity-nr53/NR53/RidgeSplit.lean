import NR53.RidgeBorn
import NR53.RidgeRound
import NR53.FlagScan

/-! Compile the stored block names to a rectangular tag array.
At time zero there are no cuts. The terminal hit supplies the clock. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI.Capture
section
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s : Arena F p r N} {u : HI.Frame F} {z : Ordinary.State F} {d : ℕ}

section

def shelf (y : Reels F) (k : ℕ) := (y.2 k).2.2.2.2

def marks (a p n : ℕ) (y : Reels F) : Mem Tags :=
  tab (fun _ => 0) (a+1) fun k =>
    if k = 0 then fun _ => 0 else labels p n (shelf y (k-1))

omit [Field F] [DecidableEq F] in
theorem marks_zero (a p n : ℕ) (y : Reels F) :
    marks a p n y 0 = fun _ => 0 := by simp [marks]

omit [Field F] [DecidableEq F] in
theorem marks_succ {n₀ : ℕ} (y : Reels F) (w : k < a) :
    marks a p n₀ y (k+1) = labels p n₀ (shelf y k) := by
  rw [marks,tab_in _ _ (Nat.succ_lt_succ w)]
  simp

abbrev extent (z : Ordinary.State F) := span z.1.pairs z.1.rows (reserve z)

def extract (c : Simulation F) (z : Ordinary.State F) (d : ℕ) :=
  marks (d/2) z.1.pairs (extent z) (c.saved z (d/2+1))

theorem series (h : Tall z d) :
    Series (cfg (pairsAt z.1 z.2) (unitsAt z.1 z.2) (reserve z)) (d/2) (frameAt z) :=
  (tracker (initial z) (Nat.le_add_right _ _)).series (fun _ w => clear_at h w)

theorem extracted (c : Simulation F) (h : Tall z d) :
    Archive (cfg (pairsAt z.1 z.2) (unitsAt z.1 z.2) (reserve z))
      (pos z.1.pairs z.1.rows (reserve z)) (d/2) (frameAt z) (extract c z d) := by
  have v := series h
  refine ⟨v,?_,?_⟩
  · intro k w
    cases k with
    | zero =>
      intro H
      rw [extract,marks_zero]
      constructor
      · exact fun m => (notMem_empty _ (v.empty ▸ m.1)).elim
      · rintro ⟨⟨x,hx⟩,i,rfl⟩
        simp [in_part] at hx
    | succ k =>
      rw [extract,marks_succ _ w]
      exact label_classes (c.stored h (by omega)) (v.rungs _ w)
  · intro k w j b
    cases k with
    | zero => rw [extract,marks_zero];exact Nat.zero_le _
    | succ k =>
      rw [extract,marks_succ _ w]
      exact label_bound (c.stored h (by omega)) j b

end

/-! Reading the representative is a logarithmic disjoint-set
operation. Only filtering a representative already read takes constant time. -/
section
variable {I : Type*} {T : I → ℝ} {X : Type}

theorem paid_labels (p n : I → ℕ) (u : I → HI.Frame F)
    (v : I → ℝ) (h : Budget T) (l : Budget v)
    (b : ∀ i, (limit (u i):ℝ) ≤ v i) (w : ∀ i, (n i:ℝ)*v i ≤ T i) :
    Paid F (fun i => (p i,n i,u i)) (fun i => labels (p i) (n i) (u i)) T := by
  let a := fun i => (p i,n i,u i)
  have z := Paid.input (F := F) (a := a) (T := T)
  apply Paid.tabulate (n := n) (U := v)
    (f := fun i j => encode (p i) j (nameOf (index (u i)) j)) h l 1
    (by simpa using w) z.snd.fst ((Fixed.num 0).paid _ h)
  have ht : Budget (fun j : Tick n => v j.1) := fun j => l _
  have f := Paid.input (F := F) (a := fun j : Tick n => (a j.1,j.2.val))
    (T := fun j => v j.1)
  have t := f.fst.snd.snd
  have m := Union.paid_find t.snd.snd.snd.fst.fst t.fst.snd.fst f.snd ht (fun j => b j.1)
  have d := Fixed.var (F := F) (X := ℕ × ℕ × ℕ)
  have g := (d.snd.snd.lt ((Fixed.num 2).times d.fst)).by_test (.num 0)
    ((d.snd.fst.eq d.snd.snd).by_test (.num 0) (d.snd.snd.inc (.num 1)))
  exact (f.fst.fst.pair (f.snd.pair m)).thenFixed g ht

theorem paid_marks (a p n : I → ℕ) (y : I → Reels F)
    (v : I → ℝ) (h : Budget T) (l : Budget v) (hn : ∀ i, 0 < n i)
    (b : ∀ i k, k ≤ a i → (limit (shelf (y i) k):ℝ) ≤ v i)
    (w : ∀ i, ((a i:ℝ)+1)*((n i:ℝ)*v i) ≤ T i) :
    Paid F (fun i => (a i,p i,n i,y i)) (fun i => marks (a i) (p i) (n i) (y i)) T := by
  let x := fun i => (a i,p i,n i,y i)
  let m := fun i => a i+1
  let U := fun i => (n i:ℝ)*v i
  have hu : Budget U := fun i => one_le_mul_of_one_le_of_one_le (by exact_mod_cast hn i) (l i)
  have f := Fixed.var (F := F) (X := ℕ × ℕ × ℕ × Reels F)
  apply Paid.tabulate (n := m) (U := U)
    (f := fun i k => if k = 0 then fun _ => 0 else labels (p i) (n i) (shelf (y i) (k-1)))
    h hu 1 (by simpa [m,U] using w) ((f.fst.inc (.num 1)).paid x h) ((Fixed.num 0).empty.paid _ h)
  let z := fun j : Tick m => (x j.1,j.2.val)
  have ht : Budget (fun j : Tick m => U j.1) := fun j => hu _
  have d := Fixed.var (F := F) (X := (ℕ × ℕ × ℕ × Reels F) × ℕ)
  have g := d.fst.snd
  have t := (g.snd.snd.snd.get (d.snd.dec (.num 1))).snd.snd.snd.snd
  have r := (g.fst.pair (g.snd.fst.pair t)).paid z ht
  have q := r.seq (paid_labels (I := Tick m) (fun j => p j.1) (fun j => n j.1)
    (fun j => shelf (y j.1) (j.2.val-1)) (fun j => v j.1) ht (fun j => l _)
    (fun j => b _ _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ j.2.isLt))) (fun _ => le_rfl))
  have m := Fixed.var (F := F) (X := ℕ × Tags)
  exact ((d.snd.paid z ht).pair q).thenFixed
    ((m.fst.eq (.num 0)).by_test (Fixed.num 0).empty m.snd) ht

end

end

/-! A compact list of active cuts, each identified by its birth
round and a scalar block address. Each membership query is one table lookup. -/
section
open UMP.HI UMP.HI.Config UMP.HI.Model Finset
variable {V F : Type} {s t : UMP.HI.State V F} {c : Config V}
  {x y b : V} {k j : ℕ} {H K : Finset V} {mask : V → Bool}
variable [DecidableEq V] [Fintype V] {a n i l : ℕ} {g : Mem Tags}
   {R : ℕ → UMP.HI.State V F} {e : V ≃ Fin n}

section

def changes (a n : ℕ) (g : Mem Tags) :=
  tab (fun _ => false) a (fun k => delta n (g k) (g (k+1)))

def accepts (n : ℕ) (f : Mem (Mem Bool)) (j : ℕ) :=
  f (j/n) (j%n+1)

def roster (a n : ℕ) (g : Mem Tags) : Ids :=
  enumerate (accepts n (changes a n g)) (a*n)

def get (e : V ≃ Fin n) (g : Mem Tags) (d : ℕ) :=
  part e (g (d/n+1)) (d%n)

def test (g : Mem Tags) (n d i : ℕ) :=
  decide (g (d/n+1) i = d%n+1)

omit [DecidableEq V] in
theorem test_spec (d : ℕ) :
    test g n d (e x).val = true ↔ x ∈ get e g d := by
  simp only [test,get,decide_eq_true_eq,in_part]

theorem slot {d : ℕ} (m : d < a*n) :
    accepts n (changes a n g) d = delta n (g (d/n)) (g (d/n+1)) (d%n+1) := by
  have pos : 0 < n := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at m;omega
  rw [accepts,changes,tab_in _ _ ((Nat.div_lt_iff_lt_mul pos).mpr m)]

theorem slot_ok {d : ℕ} (m : d < a*n) (h : accepts n (changes a n g) d = true) :
    d/n < a ∧ d%n < n ∧ delta n (g (d/n)) (g (d/n+1)) (d%n+1) = true := by
  have pos : 0 < n := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,mul_zero] at m;omega
  exact ⟨(Nat.div_lt_iff_lt_mul pos).mpr m,Nat.mod_lt _ pos,(slot m).symm.trans h⟩

variable [Field F] [DecidableEq F] (w : Archive c e a R g)
namespace Archive
include w

omit [Field F] [DecidableEq F] in
theorem read (i : Fin (roster a n g).1) :
    let d := (roster a n g).2 i.val
    get e g d ∈ Series.Live c a R ∧ (R (a+1)).tick (get e g d) = d/n := by
  obtain ⟨m,l⟩ := (enumerate_spec (accepts n (changes a n g)) (a*n)).valid _ i.isLt
  obtain ⟨h,_,q⟩ := slot_ok m l
  exact w.born h q

omit [Field F] [DecidableEq F] in
theorem inj {i j : Fin (roster a n g).1}
    (eq : get e g ((roster a n g).2 i.val) = get e g ((roster a n g).2 j.val)) : i = j := by
  have l := (w.read i).2
  have r := (w.read j).2
  let d := roster a n g
  have k : d.2 i.val/n = d.2 j.val/n := l.symm.trans
    ((congrArg (R (a+1)).tick eq).trans r)
  have v := enumerate_spec (accepts n (changes a n g)) (a*n)
  obtain ⟨a₁,a₂⟩ := v.valid _ i.isLt
  obtain ⟨_,_,o⟩ := slot_ok a₁ a₂
  obtain ⟨x,m⟩ := has_event o e
  change x ∈ get e g (d.2 i.val) at m
  have p : x ∈ get e g (d.2 j.val) := by rw [show get e g (d.2 j.val) = _ from eq.symm];exact m
  change x ∈ part e (g (d.2 j.val/n+1)) (d.2 j.val%n) at p
  unfold get at m
  rw [k] at m
  have t := Nat.succ.inj ((in_part.mp m).symm.trans (in_part.mp p))
  apply Fin.ext
  apply v.inject _ i.isLt _ j.isLt
  change d.2 i.val = d.2 j.val
  exact (Nat.mod_add_div (d.2 i.val) n).symm.trans (by rw [k,t,Nat.mod_add_div])

end Archive

end

/-! A bijection between the compact cut numbers and the entire
positive laminar family, together with the timestamp and membership readers. -/
section
variable [Field F] [DecidableEq F]
namespace Archive
variable (w : Archive c e a R g)

include w in
omit [Field F] [DecidableEq F] in
theorem reaches (h : H ∈ Series.Live c a R) :
    ∃ i : Fin (roster a n g).1, get e g ((roster a n g).2 i.val) = H := by
  obtain ⟨k,hk,i,hi,m,u⟩ := w.covers h
  let j := i + k*n
  have p : 0 < n := Nat.zero_lt_of_lt hi
  have d : j/n = k := by simp [j,Nat.add_mul_div_right _ _ p,Nat.div_eq_of_lt hi]
  have r : j%n = i := by simp [j,Nat.mod_eq_of_lt hi]
  have b : j < a*n := (Nat.div_lt_iff_lt_mul p).mp (d.trans_lt hk)
  have f : accepts n (changes a n g) j = true := by rw [slot b,d,r]; exact m
  obtain ⟨v,l,q⟩ := (enumerate_spec _ _).all _ b f
  refine ⟨⟨v,l⟩,?_⟩
  change get e g ((roster a n g).2 v) = _
  rw [show (roster a n g).2 v = j from q,get,d,r]
  exact u.symm

def order (w : Archive c e a R g) :
    Fin (roster a n g).1 ≃ ↥(Series.Live c a R) where
  toFun i := ⟨get e g ((roster a n g).2 i.val),(w.read i).1⟩
  invFun H := (w.reaches H.property).choose
  left_inv i := w.inj (w.reaches (w.read i).1).choose_spec
  right_inv H := Subtype.ext (w.reaches H.property).choose_spec

omit [Field F] [DecidableEq F] in
theorem time (w : Archive c e a R g) (i : Fin (roster a n g).1) :
    (R (a+1)).tick (w.order i).val = (roster a n g).2 i.val/n := (w.read i).2

omit [Field F] [DecidableEq F] in
theorem member (w : Archive c e a R g) (i : Fin (roster a n g).1) (x : V) :
    test g n ((roster a n g).2 i.val) (e x).val = true ↔ x ∈ (w.order i).val :=
  test_spec _

end Archive
end

end

/-! Materialize the event bits once, then enumerate addresses in
round order. Neither the type of cuts nor its cardinality is a code input. -/
section
open Finset UMP.HI UMP.HI.Reverse UMP.HI.Config UMP.Dictionary
open Route
variable {r p N j k a : ℕ} {J : Selection p} {S : Selection r}
  {F : Type} [Field F] [DecidableEq F] {M : Three.Data J S F}
variable {s : Arena F p r N} {u : HI.Frame F} {z : Ordinary.State F} {d : ℕ}

section
variable {I : Type*} {T : I → ℝ} {X : Type}

theorem paid_roster (a n : I → ℕ) (g : I → Mem Tags) (hn : ∀ i, 0 < n i)
    (h : Budget T) (w : ∀ i, (a i:ℝ)*n i ≤ T i) :
    Paid F (fun i => (a i,n i,g i)) (fun i => roster (a i) (n i) (g i)) T := by
  let x := fun i => (a i,n i,g i)
  let U := fun i => (n i:ℝ)
  have l : Budget U := fun i => by unfold U;exact_mod_cast hn i
  have v := Paid.input (F := F) (a := x) (T := T)
  have ch : Paid F x (fun i => changes (a i) (n i) (g i)) T := by
    apply Paid.tabulate (n := a) (U := U) (f := fun i k => delta (n i) (g i k) (g i (k+1)))
      h l 1 (by simpa using w) v.fst ((Fixed.bit false).empty.paid _ h)
    let t := fun j : Tick a => (x j.1,j.2.val)
    have ht : Budget (fun j : Tick a => U j.1) := fun j => l _
    have d := Fixed.var (F := F) (X := (ℕ × ℕ × Mem Tags) × ℕ)
    have u := d.fst.snd.snd
    have y := d.fst.snd.fst.pair ((u.get d.snd).pair (u.get (d.snd.inc (.num 1))))
    exact (y.paid t ht).seq (paid_delta _ _ _ ht (fun _ => le_rfl))
  apply (v.fst.pair (v.snd.fst.pair ch)).seq
  have u := Fixed.var (F := F) (X := ℕ × ℕ × Mem (Mem Bool))
  have d := Fixed.var (F := F) (X := (ℕ × ℕ × Mem (Mem Bool)) × ℕ)
  have m := d.fst.snd.fst
  exact (u.fst.times u.snd.fst).enumerate
    ((d.fst.snd.snd.get (d.snd.quot m)).get ((d.snd.rem m).inc (.num 1))) _ h
    (by intro i; simpa using w i)

end

/-! The complete stored hit and positive-cut list have the same
asymptotic bound as a single ordinary search from the supplied chart. -/
section

abbrev File (F : Type) := (ℕ × ℕ) × Reels F × Mem Tags × Ids

def file (c : Simulation F) (z : Ordinary.State F) (d : ℕ) : File F :=
  let g := extract c z d
  ((d/2,extent z),c.saved z (d/2+1),g,roster (d/2) (extent z) g)

def cell (f : File F) (i x : ℕ) := test f.2.2.1 f.1.2 (f.2.2.2.2 i) x
def clock (f : File F) (i : ℕ) := f.2.2.2.2 i/f.1.2
def lastPanel (f : File F) := f.2.1.1.2.2.2.2

def rowsTime (z : Ordinary.State F) (d : ℕ) : ℝ :=
  (((d/2:ℕ):ℝ)+1)*((extent z:ℝ)*levels z.1)

omit [Field F] [DecidableEq F] in
theorem nonzero (z : Ordinary.State F) : 0 < extent z := by unfold extent span; omega

omit [Field F] [DecidableEq F] in
theorem time_ge (z : Ordinary.State F) (d : ℕ) :
    ((d/2:ℕ):ℝ)*extent z ≤ rowsTime z d ∧ 1 ≤ rowsTime z d := by
  have e : (1:ℝ) ≤ levels z.1 := by exact_mod_cast logFactor_pos _
  have n : (1:ℝ) ≤ extent z := by exact_mod_cast nonzero z
  have v := le_mul_of_one_le_right (zero_le_one.trans n) e
  have a : 1 ≤ ((d/2:ℕ):ℝ)+1 := by simp
  exact ⟨mul_le_mul (by simp) v (zero_le_one.trans n) (zero_le_one.trans a),
    one_le_mul_of_one_le_of_one_le a (n.trans v)⟩

omit [DecidableEq F] in
theorem time_le (h : Tall z d) : rowsTime z d ≤ ((3:ℕ):ℝ)*runTime z.1 := by
  have n : extent z ≤ 3*(spanSize z.1+1) := by unfold extent span reserve spanSize;omega
  have e : d/2+1 ≤ z.1.rows+1 := by have := cutoff h;omega
  unfold rowsTime runTime prepTime
  exact_mod_cast (calc
    _ ≤ (z.1.rows+1)*(3*(spanSize z.1+1)*levels z.1) :=
      Nat.mul_le_mul e (Nat.mul_le_mul_right _ n)
    _ = _ := by ring)

variable {I : Type*}

theorem paid_file (c : Simulation F) (x : I → Ordinary.State F) (d : I → ℕ)
    (h : ∀ i, Tall (x i) (d i)) :
    Paid F (fun i => (Route.entry (x i),d i)) (fun i => file c (x i) (d i))
      (fun i => runTime (x i).1) := by
  let y := fun i => c.saved (x i) (d i/2+1)
  let g := fun i => extract c (x i) (d i)
  let T := fun i => rowsTime (x i) (d i)
  have ht : Budget T := fun i => (time_ge _ _).2
  have v := Paid.input (F := F) (a := fun i => (Route.entry (x i),d i))
    (T := fun i => runTime (x i).1)
  have q := (load_bound x).budget
  have m := v.snd.thenFixed (Fixed.var.quot (.num 2)) q
  have b := Fixed.var (F := F) (X := ℕ × ℕ)
  have f := v.fst.fst.fst.fst.thenFixed ((b.pair (.num 0)).seq dims_fixed) q
  have l := c.paid_saved x d h
  have u := v.fst.fst.fst.fst.snd
  have r := paid_marks (fun i => d i/2) (fun i => (x i).1.pairs) (fun i => extent (x i)) y
    (fun i => levels (x i).1) ht (fun i => by dsimp only; exact_mod_cast logFactor_pos _)
    (fun _ => nonzero _) (fun i k j => by
      exact le_of_eq (congrArg Nat.cast ((c.stored (h i) j).book.levels))) (fun _ => le_rfl)
  have out := (m.pair (u.pair (f.fst.pair l))).seq
    (r.grow 3 (fun i => time_le (h i)))
  have p := paid_roster (F := F) (fun i => d i/2) (fun i => extent (x i)) g
    (fun _ => nonzero _) ht (fun i => (time_ge _ _).1)
  exact (m.pair f.fst).pair (l.pair (out.pair ((m.pair (f.fst.pair out)).seq
    (p.grow 3 (fun i => time_le (h i))))))

end

/-! The block tag of a positive cut at its birth is the address
of the unique split bud, plus one. The tag array and the final chart come
from the same successful pass. -/
section
open UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.Frozen (Cross Pivot)
variable {t : UMP.HI.State (Node p r N) F} {f : File F} {H : Finset (Node p r N)}
  {x y : Node p r N} {q : Node p r N × Node p r N} {ds : List (Step2 (Node p r N))}
  {T : UMP.Stored.Packed F J S} {A : Mat F r p}

def belongs (f : File F) (k x : ℕ) := f.2.2.1 (k+1) x

def crossAt (t : UMP.HI.State (Node p r N) F) (f : File F) (H : Finset (Node p r N)) :=
  ∃ q ∈ t.dummy, q.1 ∈ H ∧ q.2 ∉ H ∧
    ∀ z, z ∈ H ↔ belongs f (t.tick H) (ident z) = ident q.2+1

structure Mapped (J : Selection p) (S : Selection r) (t : UMP.HI.State (Node p r N) F)
    (a : ℕ) (f : File F) : Prop where
  height : f.1.1 = a
  width : f.1.2 = span p r N
  view : Displays J S N t (lastPanel f)
  lookup : ∃ e : Fin f.2.2.2.1 ≃ ↥(cuts J S t a),
    ∀ i, t.tick (e i).val = clock f i.val ∧
      ∀ z, cell f i.val (ident z) = true ↔ z ∈ (e i).val
  birth : ∀ H ∈ cuts J S t a, t.tick H < a ∧ crossAt t f H
  valid : ∀ k < a, ∀ i,
    let L := part (pos p r N) (f.2.2.1 (k+1)) i
    L.Nonempty → L ∈ cuts J S t a

theorem mapped (c : Simulation F) (h : Tall z d) :
    Mapped (pairsAt z.1 z.2) (unitsAt z.1 z.2) (frameAt z (d/2+1)) (d/2) (file c z d) := by
  have e := extracted c h
  refine ⟨rfl,rfl,c.displays h le_rfl,⟨e.order,fun i => ⟨e.time i,e.member i⟩⟩,?_,?_⟩
  · intro H m
    obtain ⟨k,w,v⟩ := e.series.live_iff.mp m
    obtain ⟨l,g,r⟩ := (e.series.window w).mp v
    let a := (frameAt z (d/2+1)).tick H
    have ha : a < d/2 := g.trans_lt w
    have b := (e.series.window ha).mpr ⟨l,le_rfl,g.trans_lt r⟩
    obtain ⟨ne,y,ry,n⟩ := b
    have ack := tracker (initial z) (Nat.le_add_right _ z.1.rows)
    have done : ∀ j < d/2+1, (cfg (pairsAt z.1 z.2) (unitsAt z.1 z.2) (reserve z)).before
        (fill (initial z) (reserve z+1)) j = .done (frameAt z j) :=
      fun j hj => clear_at h (Nat.le_of_lt_succ hj)
    obtain ⟨q,u,bud,inside,out⟩ := ack.bud (done _ (Nat.succ_lt_succ ha))
      (((e.series.seen (by omega : a+1 ≤ d/2+1)).mpr ⟨l,Nat.lt_succ_self _⟩)) n
    refine ⟨ha,q,ack.incl (Nat.succ_le_succ ha.le) done u,inside,out,fun v => ?_⟩
    rw [bud]
    change v ∈ H ↔ extract c z d (a+1) (ident v) = ident y + 1
    rw [extract,marks_succ _ ha,n]
    exact ((named_iff (c.stored h ha.le) v y).trans (and_iff_right ry)).symm
  · intro k hk i L ne
    have top := (e.groups _ hk L).mpr ⟨ne,i,rfl⟩
    exact e.series.live_iff.mpr ⟨k,hk,(e.series.rungs _ hk _).mp top⟩

/-! A retained pair is detected by comparing two scalar labels per
completed round. Zero is the label for membership in no current cut. -/
section

def splitsPair (f : File F) (x y : ℕ) :=
  NR53.flagged f.1.1 (fun k => !(decide (belongs f k x = belongs f k y)))

namespace Mapped
variable (m : Mapped J S t a f)

include m in
omit [DecidableEq F] in
theorem different (l : k < a)
    (e : belongs f k (ident x) ≠ belongs f k (ident y)) :
    ∃ H ∈ cuts J S t a, Cross H (x,y) := by
  change f.2.2.1 (k+1) (ident x) ≠ f.2.2.1 (k+1) (ident y) at e
  have on {u v : Node p r N} {b : ℕ}
      (hu : f.2.2.1 (k+1) (ident u) = b+1)
      (hv : f.2.2.1 (k+1) (ident v) ≠ b+1) :
      ∃ H ∈ cuts J S t a, u ∈ H ∧ v ∉ H := by
    let K := part (pos p r N) (f.2.2.1 (k+1)) b
    have w : u ∈ K := in_part.mpr hu
    exact ⟨_,m.valid _ l _ ⟨u,w⟩,w,fun n => hv (in_part.mp n)⟩
  cases d : f.2.2.1 (k+1) (ident x) with
  | zero =>
    cases b : f.2.2.1 (k+1) (ident y) with
    | zero => exact (e (d.trans b.symm)).elim
    | succ i =>
      obtain ⟨H,r,u,v⟩ := on b (fun h => e (h.trans b.symm))
      exact ⟨H,r,fun h => v (h.mpr u)⟩
  | succ i =>
    obtain ⟨H,r,u,v⟩ := on d (fun h => e (d.trans h.symm))
    exact ⟨H,r,fun h => v (h.mp u)⟩

include m in
omit [DecidableEq F] in
theorem split_iff :
    splitsPair f (ident x) (ident y) = true ↔ ∃ H ∈ cuts J S t a, Cross H (x,y) := by
  simp only [splitsPair,NR53.flagged_iff,m.height,Bool.not_eq_true',decide_eq_false_iff_not]
  constructor
  · rintro ⟨i,w,g⟩
    exact m.different w g
  · rintro ⟨H,h,g⟩
    obtain ⟨w,_,_,_,_,n⟩ := m.birth H h
    exact ⟨_,w,fun e => g (by change x ∈ H ↔ y ∈ H;rw [n,n,e])⟩

include m in
omit [DecidableEq F] in
theorem keep (v : q ∈ t.dummy) :
    splitsPair f (ident q.1) (ident q.2) = true ↔ q ∈ keptPairs J S t a := by
  rw [m.split_iff,keptPairs,retained_iff_positive]
  exact (and_iff_right v).symm

end Mapped

variable {X : Type} {I : Type*} {U : I → ℝ}

theorem fixed_belongs {f : X → File F} {k x : X → ℕ} (m : Fixed F f)
    (a : Fixed F k) (u : Fixed F x) :
    Fixed F (fun i => belongs (f i) (k i) (x i)) :=
  (m.snd.snd.fst.get (a.inc (.num 1))).get u

theorem paid_split (f : I → File F) (x y : I → ℕ)
    (h : Budget U) (d : ∀ i, ((f i).1.1:ℝ) ≤ U i) :
    Paid F (fun i => (f i,x i,y i)) (fun i => splitsPair (f i) (x i) (y i)) U := by
  have z := Fixed.var (F := F) (X := (File F × ℕ × ℕ) × ℕ)
  have u := fixed_belongs z.fst.fst z.snd z.fst.snd.fst
  have v := fixed_belongs z.fst.fst z.snd z.fst.snd.snd
  exact Fixed.left.fst.fst.flagged (u.eq v).neg _ h d

end

end

end

end NR53.Ordinary.HI.Capture
