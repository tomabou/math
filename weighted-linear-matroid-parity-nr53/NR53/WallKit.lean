import NR53.SparseWall
import NR53.SumTab

/-! Tags for the two ends of a physical option and one special tag
for a source. Internal links depend on a group number and an offset. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
variable {F : Type} [Field F] [DecidableEq F] {n r a b k N : ℕ}
    {s : Selection n} {Z : Selection r} {A : Mat F r n} {u : Answer}
    {t : UMP.HI.State (Node n r N) F}
    {ps : List (UMP.Frozen.Pivot (Node n r N))} {T : UMP.Stored.Packed F s Z}
    {x y : Node n r N} {ds : List (Step2 (Node n r N))}
    {o : WallOutput s Z t a} {v : Feed F}
open Ordinary.HI.Capture
variable {X : Type} {ι : Type*} {U : ι → ℝ}
  {w : Atlas F}
local notation "Λ" => Node n r N ⊕ Node n r N
local notation "Γ" => ShellGroup s Z t a

section

abbrev EndData (F : Type) := (Bool × Tag) × Sparse F

open UMP.Shell.Chain
variable {I : Type} {L st tip : I → ℕ} {m : Menu I n}
    {code : I → ℕ} {p : Index L m} {i j : Cell L m r}
    {d e : EndData F}
variable {E : Type} [Zero E] {f : I → UMP.Selection n → E}

def delayed (d : EndData F) := d.1.2.1 && !(decide (d.1.2.2.2.1 = 0))
def link (d e : EndData F) :=
  d.1.2.1 && e.1.1 && decide (e.1.2.2.1 = d.1.2.2.1) &&
    decide (e.1.2.2.2.1 + 1 = d.1.2.2.2.1)

def Key (code : I → ℕ) (d : EndData F) (i : Cell L m r) : Prop :=
  match i with
  | .inl p => d.1.1 = false ∧ Refers code d.1.2 p
  | .inr (.inl p) => d.1.1 = true ∧ d.1.2.1 = false ∧
      d.1.2.2.1 = code p.1 ∧ d.1.2.2.2.1 = offset p
  | .inr (.inr _) => d.1.1 = false ∧ d.1.2.1 = false

omit [Field F] [DecidableEq F] in
theorem Key.tag (h : Key code d i) : proper code d.1.2 i := by
  rcases i with p|p|z
  · exact h.2
  · exact h.2.1
  · exact h.2

omit [Field F] [DecidableEq F] in
theorem Key.delay (h : Key code d i) (f : I → UMP.Selection n → E) :
    delayed d = UMP.Shell.Chain.later (fun v => v.2.1) (locate f i) := by
  rcases i with p|p|z
  · simp only [delayed,h.2.ok,h.2.rank]
    change (true && !decide (offset p = 0)) = decide (offset p ≠ 0)
    simp
  · simp only [delayed,h.2.1]; rfl
  · simp only [delayed,h.2]; rfl

omit [Field F] [DecidableEq F] in
theorem Key.link [DecidableEq I] (inj : Function.Injective code)
    (h : Key code d i) (k : Key code e j) (f : I → UMP.Selection n → E) :
    link d e = forced Prod.fst (fun v => v.2.1) (locate f i) (locate f j) := by
  rcases i with p|p|z
  · rcases j with q|q|w
    · simp only [Wall.link,k.1,Bool.and_false,Bool.false_and];rfl
    · simp only [Wall.link,h.2.ok,k.1,h.2.key,k.2.2.1,h.2.rank,k.2.2.2]
      change _ = decide (q.1 = p.1 ∧ offset q + 1 = offset p)
      simp [inj.eq_iff]
    · simp only [Wall.link,k.1,Bool.and_false,Bool.false_and];rfl
  · simp only [Wall.link,h.2.1,Bool.false_and];rfl
  · simp only [Wall.link,h.2,Bool.false_and];rfl

end

/-! The internal chain and the projected alternating matrix are read by
one scalar evaluator. The projection is used only for a first chain end. -/
section
open UMP.Shell.Chain
variable {I : Type} {L st tip : I → ℕ} {m : Menu I n}
    {code : I → ℕ} {p : Index L m} {i j : Cell L m r}
    {d e : EndData F}
variable {E : Type} [Zero E] {f : I → UMP.Selection n → E}

def evalCell (w : Atlas F) (d e : EndData F) :=
  if delayed d then (if link d e then 1 else 0)
  else if delayed e then (if link e d then -1 else 0)
  else cross w d.2 e.2

def atPort (f : I → UMP.Selection n → E) (i : Cell L m r) :=
  UMP.Shell.Chain.project Prod.fst (locate f i)

omit [DecidableEq F] in
theorem Key.cell [DecidableEq I] (inj : Function.Injective code)
    (h : Key code d i) (k : Key code e j)
    (B : Table I E F r)
    (c : cross w d.2 e.2 = B (atPort f i) (atPort f j)) :
    evalCell w d e = table B f L m i j := by
  simp only [evalCell,h.delay f,k.delay f,h.link inj k f,k.link inj h f,c]
  rfl

theorem fixed_delayed {d : X → EndData F} (v : Fixed F d) :
    Fixed F (fun i => delayed (d i)) :=
  v.fst.snd.fst.both (v.fst.snd.snd.snd.fst.eq (.num 0)).neg

theorem fixed_link {d e : X → EndData F} (v : Fixed F d) (u : Fixed F e) :
    Fixed F (fun i => link (d i) (e i)) :=
  ((v.fst.snd.fst.both u.fst.fst).both (u.fst.snd.snd.fst.eq v.fst.snd.snd.fst)).both
    ((u.fst.snd.snd.snd.fst.inc (.num 1)).eq v.fst.snd.snd.snd.fst)

theorem fixed_evalCell {w : X → Atlas F} {d e : X → EndData F}
    (h : Fixed F w) (l : Fixed F d) (u : Fixed F e) :
    Fixed F (fun i => evalCell (w i) (d i) (e i)) :=
  (fixed_delayed l).branch ((fixed_link l u).branch (.lit 1) (.lit 0))
    ((fixed_delayed u).branch ((fixed_link u l).branch (.lit (-1)) (.lit 0))
      (fixed_cross h l.snd u.snd))

end

/-! One adjacent rectangle, stored with its short side first. The last
band has a size but no following table. -/
section

abbrev Stripe (F : Type) := ℕ × Mem (EndData F × EndData F)
abbrev FramePair (F : Type) := Atlas F × Stripe F × Stripe F
abbrev View (F : Type) := (ℕ × Atlas F) × Mem (Stripe F)

def incident (x : FramePair F) (i j : ℕ) :=
  evalCell x.1 (x.2.1.2 i).1 (x.2.2.2 j).2

def slab (x : FramePair F) : Slab F :=
  let h := x.2.1.1
  let w := x.2.2.1
  let A := if turn h w then rectangle w h (fun i j => incident x j i)
    else rectangle h w (incident x)
  ((h,fun _ => false),turn h w,Buffered.fresh A)

def lastSlab (h : ℕ) : Slab F :=
  ((h,fun _ => false),false,Buffered.fresh (Formula.zeroGrid F))

def segment (v : View F) (j : ℕ) : FramePair F := (v.1.2,v.2 j,v.2 (j+1))

def rack (v : View F) : Rack F :=
  (tab (lastSlab (v.2 v.1.1).1) v.1.1 (fun j => slab (segment v j)),fun _ _ => 0)

omit [DecidableEq F] in
theorem slab_entry (x : FramePair F) {i j : ℕ} (l : i < x.2.1.1) (h : j < x.2.2.1) :
    Ladder.cell (slab x) i j = incident x i j := by
  simp only [Ladder.cell,slab]
  split_ifs <;> simp only [Buffered.at_fresh,rectangle,tab,ite_true,l,h]

omit [DecidableEq F] in
theorem rack_at (v : View F) {j : ℕ} (h : j < v.1.1) :
    (rack v).1 j = slab (segment v j) := by simp [rack,tab,h]

omit [DecidableEq F] in
theorem rack_size (v : View F) {j : ℕ} (h : j ≤ v.1.1) :
    ((rack v).1 j).1.1 = (v.2 j).1 := by
  rcases h.eq_or_lt with h|h
  · subst j
    simp [rack,tab,lastSlab]
  · rw [rack_at v h];rfl

variable {V : Type} {D : Scheme V} {M : Matrix V V F} {q : View F}

structure Built (D : Scheme V) (M : Matrix V V F) (k : ℕ) (q : View F) : Prop where
  top : q.1.1 = k
  size : ∀ j ≤ k, (q.2 j).1 = D.width j
  entries : ∀ j < k, ∀ i l,
    incident (segment q j) (D.addr j i) (D.addr (j+1) l) = M (D.low j i) (D.high j l)

omit [DecidableEq F] in
theorem Built.read (h : Built D M k q) : D.Raw k (rack q) M := by
  have cap (j) (u : j ≤ k) (i : D.R j) :
      D.addr j i < (q.2 j).1 := by
    rw [h.size j u]
    exact (D.list j).lt i
  refine ⟨fun j hj => (rack_size q (by rw [h.top]; exact hj)).trans (h.size j hj),
    fun j hj => ?_,fun j hj => ?_,fun j hj => ?_,fun _ _ _ => rfl⟩
  all_goals rw [rack_at q (by rw [h.top]; exact hj)]
  · refine ⟨h.size j hj.le,fun i l => ?_⟩
    exact (slab_entry (segment q j) (cap j hj.le i)
      (cap (j+1) hj l)).trans (h.entries j hj i l)
  · change turn (q.2 j).1 (q.2 (j+1)).1 = _
    rw [h.size j hj.le,h.size _ hj]
  · rfl

end

/-! The price of an adjacent table is its area plus its two side lengths
and a constant. The same formula works for a zero width. -/
section

def price (x : FramePair F) : ℝ :=
  1 + x.2.1.1 + x.2.2.1 + (x.2.1.1:ℝ)*x.2.2.1

omit [Field F] [DecidableEq F] in
theorem price_pos (x : FramePair F) : 1 ≤ price x := by
  unfold price
  linarith [Nat.cast_nonneg (α := ℝ) x.2.1.1,Nat.cast_nonneg (α := ℝ) x.2.2.1,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) x.2.1.1) (Nat.cast_nonneg x.2.2.1)]

theorem fixed_incident {v : X → FramePair F} {i j : X → ℕ}
    (h : Fixed F v) (l : Fixed F i) (u : Fixed F j) :
    Fixed F (fun x => incident (v x) (i x) (j x)) :=
  fixed_evalCell h.fst (h.snd.fst.snd.get l).fst (h.snd.snd.snd.get u).snd

theorem paid_slab (q : ι → FramePair F) :
    Paid F q (fun i => slab (q i)) (fun i => price (q i)) := by
  let T := fun i => price (q i)
  have h : Budget T := fun i => price_pos (q i)
  have le (i) :
      ((q i).2.1.1:ℝ) ≤ T i ∧ ((q i).2.2.1:ℝ) ≤ T i ∧
      ((q i).2.1.1:ℝ)*(q i).2.2.1 ≤ T i := by
    unfold T price
    have a := Nat.cast_nonneg (α := ℝ) (q i).2.1.1
    have b := Nat.cast_nonneg (α := ℝ) (q i).2.2.1
    refine ⟨?_,?_,?_⟩ <;> linarith [mul_nonneg a b]
  have f := Fixed.var (F := F) (X := FramePair F)
  have x := Fixed.var (F := F) (X := (FramePair F × ℕ) × ℕ)
  have g := (f.snd.snd.fst.lt f.snd.fst.fst).paid q h
  have l := Fixed.payRect f.snd.fst.fst f.snd.snd.fst
    (fixed_incident x.fst.fst x.fst.snd x.snd) q h le
  have u := Fixed.payRect f.snd.snd.fst f.snd.fst.fst
    (fixed_incident x.fst.fst x.snd x.fst.snd) q h (by
      intro i
      exact ⟨(le i).2.1,(le i).1,by rw [mul_comm];exact (le i).2.2⟩)
  have m := Paid.choose h g (b := fun i => rectangle (q i).2.2.1 (q i).2.1.1
    (fun j k => incident (q i) k j))
    (d := fun i => rectangle (q i).2.1.1 (q i).2.2.1 (incident (q i)))
    (u.pull Subtype.val) (l.pull Subtype.val)
  exact ((f.snd.fst.fst.pair (Fixed.bit false).empty).paid q h).pair
    (g.pair (m.thenFixed (Buffered.fixed_fresh Fixed.var) h))

end

/-! Sum the actual dimensions of the adjacent tables. A constant-sized
last slab still carries the correct width. -/
section

def bill (q : View F) := ∑ j ∈ range q.1.1, price (segment q j)

theorem paid_rack (q : ι → View F) (h : Budget U) (c : ℕ)
    (le : ∀ i, bill (q i) ≤ c*U i) :
    Paid F q (fun i => rack (q i)) U := by
  have x := Fixed.var (F := F) (X := View F)
  have y := Fixed.var (F := F) (X := View F × ℕ)
  have e := (x.snd.get x.fst.fst).fst
  have last : Fixed F (fun v : View F => lastSlab (v.2 v.1.1).1) :=
    (e.pair (Fixed.bit false).empty).pair ((Fixed.bit false).pair
      (Buffered.fixed_fresh (Fixed.lit 0).empty.empty))
  have g : Fixed F (fun i : View F × ℕ => segment i.1 i.2) :=
    y.fst.fst.snd.pair ((y.fst.snd.get y.snd).pair (y.fst.snd.get (y.snd.inc (.num 1))))
  let n := fun i => (q i).1.1
  let s := fun i : Tick n => segment (q i.1) i.2.val
  have b : Budget (fun i => price (s i)) := fun i => price_pos _
  have z := (g.paid (fun i : Tick n => (q i.1,i.2.val)) b).seq (paid_slab s)
  have u := Paid.sumTab (f := fun i j => slab (segment (q i) j))
    (U := fun i j => price (segment (q i) j)) h (fun _ _ _ => price_pos _) c le
    (x.fst.fst.paid q h) (last.paid q h) z
  exact u.pair ((Fixed.num 0).empty.empty.paid q h)

variable {V : Type} {D : Scheme V} {M : Matrix V V F} {q : View F}
omit [DecidableEq F] in
theorem Built.fee (h : Built D M k q) (cap : ∀ i ≤ k, D.width i ≤ 12*N)
    (area : D.area k ≤ 30*(N:ℝ)*r) (steps : k ≤ r) (pos : 0 < N) :
    bill q ≤ 55*((r:ℝ)*N) := by
  rw [bill,h.top]
  calc
    _ ≤ ∑ j ∈ range k, (25*(N:ℝ) + (D.width j:ℝ)*D.width (j+1)) := by
      apply sum_le_sum
      intro j hj
      have u := mem_range.mp hj
      have l : (D.width j:ℝ) ≤ 12*N := by exact_mod_cast cap _ u.le
      have t : (D.width (j+1):ℝ) ≤ 12*N := by exact_mod_cast cap _ u
      have v : 1 ≤ (N:ℝ) := by exact_mod_cast pos
      simp only [price,segment,h.size j u.le,h.size _ u]
      linarith
    _ ≤ _ := by
      rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
      have m : (k:ℝ)*N ≤ (r:ℝ)*N := by gcongr
      unfold Scheme.area at area
      linarith

end

/-! The decoder is supplied with addresses for individual incidence
records. Each tag keeps the handle to its original support. -/
section

def zeroTag : Tag := (false,0,0,fun _ => false)

def down (x : Stripe F) := tab zeroTag x.1 (fun i => (x.2 i).1.1.2)
def up (x : Stripe F) := tab zeroTag x.1 (fun i => (x.2 i).2.1.2)
def catalog (v : View F) : Catalog :=
  (tab (fun _ => zeroTag) v.1.1 (fun i => down (v.2 i)),
    tab (fun _ => zeroTag) v.1.1 (fun i => up (v.2 (i+1))))

omit [Field F] [DecidableEq F] in
theorem down_at {v : View F} {i j : ℕ} (h : i < v.1.1) (l : j < (v.2 i).1) :
    (catalog v).1 i j = ((v.2 i).2 j).1.1.2 := by simp [catalog,down,tab,h,l]

omit [Field F] [DecidableEq F] in
theorem up_at {v : View F} {i j : ℕ} (h : i < v.1.1) (l : j < (v.2 (i+1)).1) :
    (catalog v).2 i j = ((v.2 (i+1)).2 j).2.1.2 := by simp [catalog,up,tab,h,l]

theorem fixed_zeroTag : Fixed F (fun _ : X => zeroTag) :=
  (Fixed.bit false).pair ((Fixed.num 0).pair ((Fixed.num 0).pair (Fixed.bit false).empty))

theorem paid_catalog (q : ι → View F) (h : Budget U) {R : ι → ℝ}
    (z : Budget R) (c : ℕ) (sz : ∀ i, (q i).1.1 * R i ≤ c * U i)
    (cap : ∀ i j, j ≤ (q i).1.1 → ((q i).2 j).1 ≤ R i) :
    Paid F q (fun i => catalog (q i)) U := by
  let n := fun i => (q i).1.1
  let step := fun j : Tick n => (q j.1,j.2.val)
  have b : Budget (fun i : Tick n => R i.1) := fun i => z _
  have x := Fixed.var (F := F) (X := View F)
  have y := Fixed.var (F := F) (X := View F × ℕ)
  have p := Fixed.var (F := F) (X := (View F × ℕ) × ℕ)
  have l := (y.fst.snd.get y.snd).fst
  have u := (y.fst.snd.get (y.snd.inc (.num 1))).fst
  have downCost := Fixed.payTab l fixed_zeroTag
    (((p.fst.fst.snd.get p.fst.snd).snd.get p.snd).fst.fst.snd)
    step b (fun i => cap _ _ i.2.isLt.le)
  have upCost := Fixed.payTab u fixed_zeroTag
    (((p.fst.fst.snd.get (p.fst.snd.inc (.num 1))).snd.get p.snd).snd.fst.snd)
    step b (fun i => cap _ _ i.2.isLt)
  have length := x.fst.fst.paid q h
  have empty := (fixed_zeroTag (F := F)).empty.paid q h
  exact (Paid.tabulate (f := fun i j => down ((q i).2 j)) h z c sz length empty downCost).pair
    (Paid.tabulate (f := fun i j => up ((q i).2 (j+1))) h z c sz length empty upCost)

end

/-! A kit has one numbered row per port, plus the source inverse and
the ordered middle pairs. It carries no precomputed grid or cursor. -/
section

abbrev Kit (F : Type) := View F × ListData × Mem ℕ

def build (q : Kit F) : Feed F := ((q.2.1,rack q.1),catalog q.1,q.2.2)

structure FitsKit (q : Kit F) (r N : ℕ) : Prop where
  positive : 0 < r
  wide : r ≤ N
  steps : q.1.1.1 ≤ r
  cap : ∀ i ≤ q.1.1.1, (q.1.2 i).1 ≤ 12*N
  fee : bill q.1 ≤ 55*((r:ℝ)*N)

theorem paid_build (q : ι → Kit F) (r N : ι → ℕ) (h : ∀ i, FitsKit (q i) (r i) (N i)) :
    Paid F q (fun i => build (q i)) (fun i => (r i:ℝ)*N i) := by
  let T := fun i => (r i:ℝ)*N i
  have pos := fun i => (h i).positive.trans_le (h i).wide
  have b : Budget T := (Budget.of_nat (fun i => (h i).positive)).mul (Budget.of_nat pos)
  have m := Paid.input (F := F) (a := q) (T := T)
  have v := paid_rack (fun i => (q i).1) b 55 (fun i => by
    norm_num;exact (h i).fee)
  have p : Budget (fun i => 12*(N i:ℝ)) := by
    intro i;have z : 1 ≤ (N i:ℝ) := by exact_mod_cast pos i
    dsimp; linarith
  have w := paid_catalog (fun i => (q i).1) b p 12 (by
    intro i
    have u : ((q i).1.1.1:ℝ) ≤ r i := by exact_mod_cast (h i).steps
    unfold T;push_cast
    rw [← mul_assoc,mul_comm _ (12:ℝ),mul_assoc]
    gcongr)
    (by intro i j l;exact_mod_cast (h i).cap j l)
  exact (m.snd.fst.pair (m.fst.seq v)).pair ((m.fst.seq w).pair m.snd.snd)

variable {I : Type} {L st tip : I → ℕ} {m : Menu I n}
    {code : I → ℕ} {p : Index L m} {i j : Cell L m r}
    {d e : EndData F} {G : Matrix (Cell L m r) (Cell L m r) F}
    {P : Cell L m r → EndData F → Prop}

structure Interface (code : I → ℕ) (G : Matrix (Cell L m r) (Cell L m r) F)
    (w : Atlas F) (P : Cell L m r → EndData F → Prop) : Prop where
  unique : Function.Injective code
  read : ∀ i d, P i d → proper code d.1.2 i
  meet : ∀ i j d e, P i d → P j e → evalCell w d e = G i j

variable [Fintype I] [LinearOrder I]
local notation "D" => model L m st tip a Z
local notation "B" => Band L m st tip a Z
variable {q : Kit F}

structure Outlined (st tip : I → ℕ) (a : ℕ) (Z : Selection r)
    (P : Cell L m r → EndData F → Prop) (q : Kit F) : Prop where
  layers : q.1.1.1 = a+1
  size : ∀ j ≤ a+1, (q.1.2 j).1 = (model L m st tip a Z).width j
  low : ∀ j < a+1, ∀ i, P ((model L m st tip a Z).low j i)
    (((q.1.2 j).2 ((model L m st tip a Z).addr j i)).1)
  high : ∀ j < a+1, ∀ i, P ((model L m st tip a Z).high j i)
    (((q.1.2 (j+1)).2 ((model L m st tip a Z).addr (j+1) i)).2)
  count : (centralPairs L m st tip a Z).length = q.2.1.1
  list : (model L m st tip a Z).Lists (a+1) q.2.1.2 0 (centralPairs L m st tip a Z)
  inv : ∀ i : ↥Z, q.2.2 i.val = (model L m st tip a Z).addr 0 i

end

/-! Raw records give a pair of sparse vectors and their ordinary
scalar metadata. The two positions of a record may have opposite roles
on opposite sides of the middle. -/
section

abbrev Item (F : Type) := (ℕ × ℕ) × Tag × Sparse F × Sparse F
def fromStart (z : Item F) := z.1.1 + z.2.1.2.2.1
def endLevel (a : ℕ) (z : Item F) := 2*a+1-fromStart z
def outBit (z : Item F) := if z.2.1.2.2.1 % 2 = z.1.2 then 1 else (0:ℕ)
def atLevel (a : ℕ) (z : Item F) := min (endLevel a z) (fromStart z+1)
def includeAt (a j : ℕ) (z : Item F) :=
  decide ((endLevel a z + outBit z) % 2 = 1) && decide (atLevel a z = j)
def leftEnd (w : Atlas F) (a : ℕ) (z : Item F) : EndData F :=
  ((false,z.2.1), restrict w (2*a+1-z.1.1) (1-z.1.2) z.2.2.1)
def rightEnd (w : Atlas F) (z : Item F) : EndData F :=
  ((true,false,z.2.1.2),restrict w (fromStart z+1) (outBit z) z.2.2.2)
def showEnd (w : Atlas F) (a : ℕ) (z : Item F) (b : Bool) :=
  let l := leftEnd w a z
  let r := rightEnd w z
  if endLevel a z ≤ fromStart z+1 then (if b then r else l) else (if b then l else r)

def sourceEnd (w : Atlas F) (n i : ℕ) : EndData F :=
  ((false,zeroTag),restrict w 0 1 (basePoint (true,2*n+i) 1))

variable {I : Type} {L st tip : I → ℕ} {m : Menu I n}
    {code : I → ℕ} {p : Index L m} {i j : Cell L m r}
    {d e : EndData F} {G : Matrix (Cell L m r) (Cell L m r) F}
    {P : Cell L m r → EndData F → Prop}

structure Info (code st tip : I → ℕ) (p : Index L m) (z : Item F) : Prop where
  refers : Refers code z.2.1 p
  start : z.1.1 = st p.1
  bit : z.1.2 = tip p.1

variable {z : Item F}

omit [Field F] [DecidableEq F] in
theorem Info.at_level (h : Info code st tip p z) (a j : ℕ) :
    includeAt a j z = true ↔ Layout.Live st tip (2*a+1) p ∧ Layout.depth st a p = j := by
  simp only [includeAt,atLevel,endLevel,fromStart,outBit,h.start,h.bit,h.refers.rank,
    Bool.and_eq_true,decide_eq_true_eq,Layout.Live,Layout.depth]

structure Delivers (P : Cell L m r → EndData F → Prop) (st : I → ℕ)
    (w : Atlas F) (a : ℕ) (p : Index L m) (z : Item F) : Prop where
  left : P (.inl p) (leftEnd w a z)
  right : P (.inr (.inl p)) (rightEnd w z)
  start : z.1.1 = st p.1
  offset : z.2.1.2.2.1 = Layout.offset p

omit [DecidableEq F] in
theorem Delivers.located (h : Delivers P st w a p z) (b : Bool) :
    P (Layout.port st a p b) (showEnd w a z b) := by
  simp only [Layout.port,showEnd,endLevel,fromStart,h.start,h.offset]
  split_ifs <;> first | exact h.left | exact h.right

end

end NR53.Ladder.Wall
