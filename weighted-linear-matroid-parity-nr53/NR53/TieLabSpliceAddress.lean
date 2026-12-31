import NR53.TieLabRelayPay

/-! An append writes precisely one destination cell per source cell. Earlier indices remain unchanged. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Forest.Splice
open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Branched Branched.Refill Postorder Postorder.Split Contacts.Remap Observed
variable {F : Type} [Field F] [DecidableEq F] {n m c l k o d i j a b : ℕ}
  {ι : Type*} {T : ι → ℝ} {Q : ι → ℕ} {u : Postorder.Split.Table}
  {y : Refill.File F} {vr : Fast.Ranges} {labels : Mem ℕ} {fees : Mem ℤ}
  {e : Fin m ↪ Fin n} {κ : Replace.Packet F}
open Wedge.Spin.Crop
variable {X Y : Type} {α β : Mem X} {u₀ : ι → X}

def write (α : Mem X) (c l : ℕ) (β : Mem X) : Mem X := fun i =>
  if i < c then α i else if i < c+l then β (i-c) else α i

theorem prior (h : i < c) : write α c l β i = α i := ite_eq_left h

theorem pushed (h : i < l) : write α c l β (c+i) = β i := by
  simp [write,h]

theorem none (α β : Mem X) (c : ℕ) : write α c 0 β = α := by
  funext i
  simp only [write,Nat.add_zero]
  split <;> simp_all

theorem step (α β : Mem X) (c l : ℕ) :
    store (write α c l β) (c+l) (β l) = write α c (l+1) β := by
  funext i
  by_cases h : i = c+l
  · subst i
    rw [store_same,pushed (Nat.lt_succ_self _)]
  rw [store_other _ _ h]
  simp only [write,show i < c+(l+1) ↔ i < c+l by omega]

theorem pay_write {old : X → Mem Y} {len off : X → ℕ} {val : X → ℕ → Y}
    (a : ι → X) (t : Budget T) (h : ∀ i, (len (a i):ℝ) ≤ T i)
    (x : Fixed F old) (y : Fixed F off) (z : Fixed F len)
    (p : Fixed F (fun s : X × ℕ => val s.1 s.2)) :
    Paid F a (fun i => write (old (a i)) (off (a i)) (len (a i)) (val (a i))) T := by
  let e := fun i j => write (old (a i)) (off (a i)) j (val (a i))
  let n := fun i => len (a i)
  refine Paid.loop (n:=n) (s:=e) (U:=fun _ => 1) t (fun _ => le_rfl) 1
    (fun i => by simpa using h i) (z.paid a t) ?_ ?_
  · exact (x.paid a t).congr (fun i => (none _ _ _).symm)
  have q := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Y)
  have v := q.snd.put ((q.fst.fst.seq y).inc q.fst.snd) (q.fst.seq p)
  exact (v.paid (fun j : Tick n => ((a j.1,j.2.val),e j.1 j.2.val)) (fun _ => le_rfl)).congr
    (fun _ => step _ _ _ _)

/-! A packet is published with consecutive block boundaries and one certified candidate per axis and block. -/
abbrev Strip (F : Type) := Replace.Packet F × Postorder.Split.Table × Mem ℕ
abbrev Local (F : Type) := Replace.Packet F × Fast.Ranges

def vacant (F : Type) [Field F] (n : ℕ) : Strip F :=
  ((0,(n,fun _ => (0,fun _ => 0,0,0,fun _ => false)),fun _ _ => 0),
    (0,fun _ => (0,0)),fun _ => 0)

def publish (x : Local F) : Strip F :=
  (x.1,x.2.1,Flat.image 0 x.2.1.1 x.1.2.1.1 x.2.2.2)

structure Sound (n : ℕ) (x : Strip F) : Prop where
  width : x.1.2.1.1 = n
  blocks : Runs.Blocks x.1.1 (fun o => (x.1.2.1.2 o).1) x.2.1
  tracks : Pages.Compressed.Tracks x.1 x.2.1 x.2.2

theorem sound_vacant : Sound n (vacant F n) :=
  ⟨rfl,⟨rfl,rfl,fun _ b => (Nat.not_lt_zero _ b).elim,
    fun _ b => (Nat.not_lt_zero _ b).elim⟩,fun _ b => (Nat.not_lt_zero _ b).elim⟩

theorem sound_publish {x : Local F} (w : x.1.2.1.1 = n)
    (v : Fast.Good (emptyPage n a labels fees x.1) x.2) :
    Sound n (publish x) := by
  refine ⟨w,v.partition,?_⟩
  intro k b o l h i e q z
  change Flat.image 0 x.2.1.1 x.1.2.1.1 x.2.2.2 (k*x.1.2.1.1+i) = o
  change k < x.2.1.1 at b
  change i < x.1.2.1.1 at e
  rw [Nat.mul_comm k,Flat.read _ _ b e]
  refine v.hit k b o l h i (e.trans_eq w) ?_
  change x.1.2.2 o i - (if decide (i = (x.1.2.1.2 o).1) then 1 else 0) ≠ 0
  change i ≠ (x.1.2.1.2 o).1 at q
  simp only [decide_eq_true_eq,ite_eq_right q,sub_zero]
  exact z

theorem sound_run {r : Relay.Request F} (v : Relay.Valid r) :
    Sound r.2.1 (publish (Relay.run r)) :=
  sound_publish rfl (v.indexed (a:=0) (labels:=fun _ => 0) (fees:=fun _ => 0))

/-! The dense candidate array is copied by a rectangular loop with scalar entries. -/
theorem paid_publish (a : ι → Local F) (t : Budget T)
    (b : ∀ i, ((a i).2.1.1:ℝ)*((a i).1.2.1.1+1:ℝ) ≤ T i) :
    Paid F a (fun i => publish (a i)) T := by
  have x := Fixed.var (F:=F) (X:=Local F)
  have y := Fixed.var (F:=F) (X:=Local F × ℕ × ℕ)
  have v := Flat.copy (f:=fun z : Local F => z.2.2.2) a (.num 0) x.snd.fst.fst
    x.fst.snd.fst.fst ((y.fst.snd.snd.snd.get y.snd.fst).get y.snd.snd) t b
  exact Paid.input.fst.pair (Paid.input.snd.fst.pair v)

theorem paced_run (a : ι → Relay.Request F) (q : ∀ i, 1 ≤ Q i) :
    Paced F a (fun i => publish (Relay.run (a i))) (fun i => Relay.price (a i)) Q := by
  refine (Relay.paced a q).thenPaid (paid_publish _ (fun _ => Relay.price_pos _) ?_)
  intro i
  apply le_trans _ (Relay.cells_le (a i))
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)

theorem paid_vacant (a : ι → ℕ) (t : Budget T) :
    Paid F a (fun i => vacant F (a i)) T := by
  have f := ((Fixed.num (F:=F) (X:=ℕ) 0).pair ((Fixed.int 0).empty.pair
    ((Fixed.int 0).pair ((Fixed.int 0).pair (Fixed.bit false).empty)))).empty
  have z := ((Fixed.num 0).pair ((Fixed.var.pair f).pair (Fixed.lit 0).empty.empty))
  exact (z.pair (((Fixed.num 0).pair ((Fixed.num 0).pair (.num 0)).empty).pair
    (Fixed.num 0).empty)).paid a t

/-! Concatenating two strips translates the count, cuts and unique nonzero positions. -/
section
variable {x y z : Strip F} {κ₀ κ₁ : Replace.Packet F} {s g : ℕ}

def addCut (x y : Strip F) (k : ℕ) : Postorder.Split.Cursor :=
  (0,x.1.1 + cut y.2.1 (k+1))

def addPos (x y : Strip F) (i : ℕ) := x.1.1+y.2.2 i

def join (x y : Strip F) : Strip F :=
  ((x.1.1+y.1.1,(x.1.2.1.1,write x.1.2.1.2 x.1.1 y.1.1 y.1.2.1.2),
      write x.1.2.2 x.1.1 y.1.1 y.1.2.2),
    (x.2.1.1+y.2.1.1,write x.2.1.2 (x.2.1.1+1) y.2.1.1 (addCut x y)),
    write x.2.2 (x.2.1.1*x.1.2.1.1) (y.2.1.1*y.1.2.1.1) (addPos x y))

theorem cut_left (y : Strip F) (u : k ≤ x.2.1.1) :
    cut (join x y).2.1 k = cut x.2.1 k :=
  congrArg Prod.snd (prior (α:=x.2.1.2) (β:=addCut x y) (l:=y.2.1.1) (Nat.lt_succ_of_le u))

theorem cut_right (v : Sound n x) (w : Sound n y) (u : k ≤ y.2.1.1) :
    cut (join x y).2.1 (x.2.1.1+k) = x.1.1+cut y.2.1 k := by
  cases k with
  | zero =>
    rw [Nat.add_zero,cut_left _ le_rfl,v.blocks.last,w.blocks.zero,Nat.add_zero]
  | succ k =>
    rw [show x.2.1.1 + k.succ = x.2.1.1 + 1 + k by omega]
    exact congrArg Prod.snd (pushed (α:=x.2.1.2) (β:=addCut x y)
      (c:=x.2.1.1+1) (show k < y.2.1.1 from u))

theorem tip_left (y : Strip F) (u : k < x.2.1.1) :
    Runs.tip (join x y).2.1 k = Runs.tip x.2.1 k := by
  rw [Runs.tip,cut_left _ (show k+1 ≤ _ from u)]
  rfl

theorem tip_right (v : Sound n x) (w : Sound n y) (u : k < y.2.1.1) :
    Runs.tip (join x y).2.1 (x.2.1.1+k) = x.1.1+Runs.tip y.2.1 k := by
  have h : Runs.tip (join x y).2.1 (x.2.1.1+k) =
      (x.1.1+cut y.2.1 (k+1))-1 := by
    rw [Runs.tip,Nat.add_assoc,cut_right v w (show k+1 ≤ _ from u)]
  rw [h,← w.blocks.next u]
  omega

/-! Record data and translated positions read back exactly on both sides of a concatenation. -/
theorem flag_left (y : Strip F) (u : o < x.1.1) :
    (join x y).1.2.1.2 o = x.1.2.1.2 o := prior u

theorem flag_right (x : Strip F) (u : o < y.1.1) :
    (join x y).1.2.1.2 (x.1.1+o) = y.1.2.1.2 o := pushed u

theorem vec_left (y : Strip F) (u : o < x.1.1) :
    (join x y).1.2.2 o = x.1.2.2 o := prior u

theorem vec_right (x : Strip F) (u : o < y.1.1) :
    (join x y).1.2.2 (x.1.1+o) = y.1.2.2 o := pushed u

theorem flat_bound (u : k < b) (e : i < n) : k*n+i < b*n := by
  rw [Nat.mul_comm k,Nat.mul_comm b]
  exact Flat.valid u e

theorem pos_left (y : Strip F) (u : k < x.2.1.1) (e : i < x.1.2.1.1) :
    (join x y).2.2 (k*x.1.2.1.1+i) = x.2.2 (k*x.1.2.1.1+i) :=
  prior (flat_bound u e)

theorem pos_right (v : Sound n x) (w : Sound n y) (u : k < y.2.1.1)
    (e : i < x.1.2.1.1) :
    (join x y).2.2 ((x.2.1.1+k)*x.1.2.1.1+i) = x.1.1+y.2.2 (k*y.1.2.1.1+i) := by
  have t := v.width.trans w.width.symm
  rw [Nat.add_mul,Nat.add_assoc]
  change write x.2.2 (x.2.1.1*x.1.2.1.1) (y.2.1.1*y.1.2.1.1) (addPos x y)
    (x.2.1.1*x.1.2.1.1+(k*x.1.2.1.1+i)) = _
  rw [pushed (show k*x.1.2.1.1+i < y.2.1.1*y.1.2.1.1 from
    by rw [← t];exact flat_bound u e),t]
  rfl

end

end NR53.Repair.Actual.Forest.Splice
