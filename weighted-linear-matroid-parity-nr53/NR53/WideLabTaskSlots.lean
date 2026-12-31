import NR53.WideLabCutProgram
import NR53.WideLabCardContacts
import NR53.DeckTableCost
import NR53.PoolSolve
import NR53.PoolMask
import NR53.DeckShape

/-! D.3. Paid response with the scalar inserted, followed by its common sparse linear map and the original support mask. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
section
open Matrix Finset Module Skew Substitute Substitute.Pool
variable {F : Type} [Field F] {N m i j k : ℕ}
  {a b : Fin N} {L S : Set (Fin N)} {p s : Fin N → ℤ}
  {M : (Fin N → F) ≃ₗ[F] (Fin N → F)} {A : Form F (Fin N → F)}
  {G : Ext F (Fin N → F) ≃ₗ[F] Ext F (Fin N → F)}
  {v z : Mem F} {l : ℤ} {P : Recover.Tagged F (Fin N) (Fin m)}
open NR53.Recovery
variable [DecidableEq F] {δ : ℝ} {solver : Book.Solver F} {C : ℕ} {R : Region}
namespace CutInput
variable {y : CutInput F}
variable {J : Type*} {T : J → ℝ}

theorem paid_reply (d : J → CutInput F) (u : J → Mem F)
    (f : ∀ i, Fits solver C (d i) (u i) (T i)) :
    Paid F (fun i => (d i,u i)) (fun i => (d i).reply solver (u i)) T := by
  let x := fun i => (d i,u i)
  have h : Budget T := fun i => (f i).one
  have v := Paid.input (F:=F) (a:=x) (T:=T)
  have q := (v.fst.fst.fst.pair v.snd).seq
    ((SparseMap.paid_back (fun i => (d i).1.1) u).mono (fun i => (f i).sparse))
  have a := (v.fst.pair q).seq (paid_choose d u f)
  have r := (v.fst.fst.snd.pair a).thenFixed
    (Fixed.right.snd.fst.put Fixed.left Fixed.right.fst) h
  have g := (v.fst.fst.fst.pair r).seq
    ((SparseMap.paid_forward _ _).mono (fun i => (f i).sparse))
  exact ((Fixed.lit 0).paid x h).pair (g.pair a.snd.snd)

end CutInput
end

/-! D.3. The directory realizes the full projected matrix. Both passes on the actual callback outputs preserve the same determinant. -/
section
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}
namespace Blocks
variable {c : Directory} {a : Fin N}

section

theorem Layout.display (w : Layout c h L p s) (o : Outside c A D) :
    Deck.Physical (deck c) (matrix c D) (Recover.cross A) (vectors F c h) 0 := by
  constructor
  · intro i t j z _ _ u
    rw [(fields t).2.1,(fields z).2.1] at u
    exact w.same o t z u
  · intro i t j z _ _ a b
    rw [(fields t).2.1] at a
    rw [(fields z).2.1] at b
    rw [(fields t).2.2.2.2.2.2,(fields z).2.2.2.2.2.2]
    exact w.across o t z a b
  · intro i t _ _ j _;simp [touch,(fields t).2.2.2.2.2.1]
  · intro i t _ _ j _ _;simp [touch,(fields t).2.2.2.2.2.1]
  intro i t _ _ j _ _ _;simp

variable [DecidableEq F] [Nonempty V]
  {m : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}

def callback (Q : V → Tagged F (Fin N) (Fin m)) (i : V) (y : IDs) :=
  Q i (Pool.chosen m y)

theorem Layout.proper (w : Layout c h L p s) (o : Outside c A D)
    (u : Supplies (deck c) (mark h) h L p s (callback Q) g) :
    Proper ((deck c).pool true F) ((deck c).pool false F) ((deck c).table (matrix c D))
      noneChosen noneChosen (g true) (g false) :=
  ((w.contents F).seated (w.display o) u).proper

end

/-! D.3. Construct the deck in linear time and read each private or physical contact in constant time. -/
section
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ} {δ : ℝ}

section
variable {d : X → Directory} {u v : X → ℕ} {g₀ : X → Grid F}

theorem fixed_main (a : Fixed F d) (b : Fixed F u) :
    Fixed F (fun i => main (d i) (u i)) :=
  (b.lt a.fst).by_test b (b.dec a.fst)

theorem fixed_special (a : Fixed F d) (b : Fixed F u) :
    Fixed F (fun i => special (d i) (u i)) :=
  (b.lt a.fst).both (a.snd.fst.get b)

theorem fixed_card : Fixed F (fun q : Directory × ℕ => card q.1 q.2) := by
  have a := Fixed.var (F:=F) (X:=Directory × ℕ)
  have m := fixed_main a.fst a.snd
  have r := a.fst.snd.snd.snd.snd
  have t := (fixed_special a.fst a.snd).branch (r.get a.snd).neg (r.get m)
  have y := (a.snd.lt a.fst.fst).both (a.fst.snd.snd.snd.fst.get a.snd)
  exact ((a.fst.snd.fst.get m).pair (t.pair y)).pair
    ((a.fst.snd.snd.fst.get m).pair ((Fixed.int 0).pair ((Fixed.bit false).pair a.snd)))

theorem paid_deck (c : J → Directory) (w : ∀ i, Deck.Limit (deck (c i)) b (T i)) :
    Paid F c (fun i => deck (c i)) T := by
  have a := Fixed.var (F:=F) (X:=Directory)
  have n := a.fst.inc a.fst
  have h : Budget T := fun i => (w i).one
  have z := ((Fixed.bit (F:=F) (X:=Directory) false).pair ((Fixed.bit false).pair (Fixed.bit false))).pair
    ((Fixed.num 0).pair ((Fixed.int 0).pair ((Fixed.bit false).pair (Fixed.num 0))))
  exact (n.paid c h).pair (n.payTab z fixed_card c h (fun i => (w i).size))

theorem fixed_matrix (a : Fixed F d) (z : Fixed F g₀) (b : Fixed F u) (e : Fixed F v) :
    Fixed F (fun i => matrix (d i) (g₀ i) (u i) (v i)) :=
  (fixed_special a b).branch (((a.fst.inc b).eq e).by_test (.lit (-1)) (.lit 0))
    ((fixed_special a e).branch (((a.fst.inc e).eq b).by_test (.lit 1) (.lit 0))
      ((z.get (fixed_main a b)).get (fixed_main a e)))

end

/-! D.3. Only the candidate rectangle is tabulated. There is no auxiliary square table of width N. -/
abbrev Arrangement (F : Type) := Deck × (Directory × Grid F) × Pool F × Pool F

theorem fixed_cell : Fixed F (fun i : (Arrangement F × ℕ) × ℕ =>
    i.1.1.1.cell (matrix i.1.1.2.1.1 i.1.1.2.1.2) i.1.1.2.2.1 i.1.1.2.2.2 i.1.2 i.2) := by
  have a := Fixed.var (F:=F) (X:=(Arrangement F × ℕ) × ℕ)
  have z := a.fst.fst
  have l := z.snd.snd.fst
  have r := z.snd.snd.snd
  have s := (a.fst.snd.lt l.fst.fst).both (l.snd.snd.snd.fst.get a.fst.snd)
  have t := (a.snd.lt r.fst.fst).both (r.snd.snd.snd.fst.get a.snd)
  have i := l.snd.snd.fst.get a.fst.snd
  have j := r.snd.snd.fst.get a.snd
  have m := z.fst.snd.get i
  have n := z.fst.snd.get j
  have x := (m.snd.snd.snd.fst).both (m.snd.fst.eq j)
  have y := (n.snd.snd.snd.fst).both (n.snd.fst.eq i)
  exact s.branch (t.branch (.lit 0) (x.branch (.lit (-1)) (.lit 0)))
    (t.branch (y.branch (.lit 1) (.lit 0))
      (fixed_matrix z.snd.fst.fst z.snd.fst.snd m.snd.snd.snd.snd n.snd.snd.snd.snd))

theorem paid_grid (c : J → Directory) (v : J → Grid F)
    (w : ∀ i b, Deck.Limit (deck (c i)) b (T i))
    (l : ∀ i, ((deck (c i)).t true:ℝ)*(deck (c i)).t false ≤ T i) :
    Paid F (fun i => (c i,v i)) (fun i => (deck (c i)).table (matrix (c i) (v i))) T := by
  have a := Fixed.var (F:=F) (X:=Arrangement F)
  have s := Paid.input (F:=F) (a:=fun i => (c i,v i)) (T:=T)
  have r := s.fst.seq (paid_deck c (fun i => w i true))
  have u := fun b => r.seq (Deck.paid_pool (fun i => deck (c i)) (fun i => w i b))
  apply (r.pair (s.pair ((u true).pair (u false)))).seq
  exact a.snd.snd.fst.fst.snd.payRect a.snd.snd.snd.fst.snd fixed_cell _
    (fun i => (w i true).one) (fun i => ⟨(w i true).count,(w i false).count,l i⟩)

/-! D.3. The inputs to the two passes are physical arrays. Mathematical cut and accounting data are used only in the correctness proof. -/
section
variable {solver : Book.Solver F} {C m : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}

abbrev Task (F : Type) := (Directory × Grid F) × ℕ × Mem (CutInput F)

def board (q : Task F) := deck q.1.1
def contacts (q : Task F) := (board q).table (matrix q.1.1 q.1.2)
def port (q : Task F) (b : Bool) (j : ℕ) := q.2.2 ((board q).atSlot b j)
def ask (solver : Book.Solver F) (q : Task F) (b : Bool) : Child F IDs :=
  fun j => (port q b j).reply solver

def price (q : Task F) (k : Mem ℝ) (b : Bool) (j : ℕ) :=
  if (board q).active b j then max 0 (k ((board q).atSlot b j)) else 0

theorem price_nn (q : Task F) (k : Mem ℝ) (b : Bool) (j : ℕ) :
    0 ≤ price q k b j := by unfold price;split <;> simp

abbrev Handles (F : Type) := Ids × Mem (CutInput F)
def requests (solver : Book.Solver F) (d : J → Task F) (k : J → Mem ℝ) (b : Bool) :
    Requests F (Handles F) IDs J where
  pool i := (board (d i)).pool b F
  raw i := ((board (d i)).heads b,(d i).2.2)
  emptyId := noneChosen
  get i := ask solver (d i) b
  price i := price (d i) (k i) b
  nn _ _ := price_nn _ _ _ _

def choice (solver : Book.Solver F) (q : Task F) :=
  let r := requests solver (fun _ : Unit => q) (fun _ => 0)
  (r true).batch.both (r false).batch (fun _ => contacts q) ()

def commit (solver : Book.Solver F) (q : Task F) :=
  Pool.collect q.2.1 ((board q).n true) (choice solver q)

/-! D.3. Every cut record specifies its actual installed subtree, current sparse map and the side and price block tested at its pin. -/
section
variable {q : Task F} {w : Mem ℝ}

section

structure Stored (δ : ℝ) (q : Task F) (w : Mem ℝ)
    (h : V → Fin N) (L : V → Set (Fin N)) (p s : V → Fin N → ℤ)
    (Q : V → Tagged F (Fin N) (Fin m)) (A : Form F (Fin N → F)) : Prop where
  positions : Layout q.1.1 h L p s
  outside : Outside q.1.1 A q.1.2
  count : q.2.1 = m
  visit : ∀ i, let y := q.2.2 (h i).val
    ∃ (P : Tagged F (Fin N) (Fin m)), ∃ R S p₀ s₀ a l M Z G,
      CutInput.Issued y P R (L i) S p₀ s₀ a (h i) l M Z G ∧
      p i = switch a p₀ ∧ s i = switch a s₀ ∧ Q i = sent P p₀ s₀ a (h i) M Z G ∧
      y.bill δ R ≤ w (h i).val

namespace Stored
variable (r : Stored δ q w h L p s Q A) (e : Book.HandlesTime δ solver C)
include r e

theorem supplies : Supplies (board q) (mark h) h L p s (callback Q) (ask solver q) := by
  intro b j _ i v z
  change (h i).val = (board q).atSlot b j at v
  obtain ⟨P,R,S,p₀,s₀,a,l,M,Z,G,k,u,t,y,_⟩ := r.visit i
  simp only [ask,port,callback,← v,u,t,y]
  exact k.answer e

theorem run [Nonempty V] :
    Proper ((board q).pool true F) ((board q).pool false F) (contacts q)
      noneChosen noneChosen (ask solver q true) (ask solver q false) :=
  r.positions.proper r.outside (r.supplies e)

end Stored

end

/-! D.3. Every paid child invocation occurs at a named mutable slot with a genuine determinant test. -/
theorem Layout.lookup (w : Layout c h L p s) (d : j < (deck c).n b)
    (u : (deck c).active b j = true) :
    ∃ i, mark h (i,true) = (deck c).atSlot b j := by
  obtain ⟨⟨i,a⟩,v⟩ := w.labels.cover _ (Deck.taken d).1 (Deck.taken d).2.1
  have t := w.site i a
  rw [v] at t
  exact ⟨i,(t.symm.trans u) ▸ v⟩

theorem Stored.test (r : Stored δ q w h L p s Q A)
    (e : Book.HandlesTime δ solver C) (a : 0 < δ) (d : j < (board q).n b)
    {z : Mem F}
    (t : Substitute.value ((board q).t b) j ((board q).pool b F).o z
      ((board q).pool b F).start = 1)
    (n : ((board q).pool b F).needs j z = true) :
    CutInput.Fits solver C (port q b j) (((board q).pool b F).pull j z)
      (((board q).t b:ℝ)+price q w b j) := by
  have u : (board q).active b j = true :=
    (Deck.allowed F d).symm.trans (Bool.and_eq_true_iff.mp n).1
  obtain ⟨i,v⟩ := r.positions.lookup d u
  have k := ((r.positions.contents F).block d v).test t
  change (h i).val = (board q).atSlot b j at v
  obtain ⟨P,R,S,p₀,s₀,b₀,l,M,Z,G,x,f,g,_,v₀⟩ := r.visit i
  rw [f,g] at k
  rw [port,price,ite_eq_left u,← v]
  exact x.fits e a k.1 k.2
    ((v₀.trans (le_max_right _ _)).trans (le_add_of_nonneg_left (by positivity)))

/-! D.3. The certified input gives both the outgoing mask statement and all bounds needed by the program. -/
structure Ready (solver : Book.Solver F) (C : ℕ) (q : Task F) (w : Mem ℝ) : Prop where
  init : Proper ((board q).pool true F) ((board q).pool false F) (contacts q)
    noneChosen noneChosen (ask solver q true) (ask solver q false)
  step : ∀ (b : Bool) j, j < (board q).n b → ∀ z,
    Substitute.value ((board q).t b) j ((board q).pool b F).o z ((board q).pool b F).start = 1 →
    ((board q).pool b F).needs j z = true →
    CutInput.Fits solver C (port q b j) (((board q).pool b F).pull j z)
      (((board q).t b:ℝ)+price q w b j)

theorem Stored.ready [Nonempty V] (r : Stored δ q w h L p s Q A)
    (e : Book.HandlesTime δ solver C) (d : 0 < δ) : Ready solver C q w :=
  ⟨r.run e,fun _ _ t _ => r.test e d t⟩

/-! D.3. The callback code receives the indexed entry record and the pulled vector computed by the row or column pass. -/
section
variable {d : J → Task F} {k₀ : J → Mem ℝ}

theorem runs (h : ∀ i, Ready solver C (d i) (k₀ i)) (b : Bool) :
    (requests solver d k₀ b).Runs := by
  let r := requests solver d k₀ b
  let Y := r.batch.Call
  let I := {u : Y // (r.pool u.i).needs u.j u.z = true}
  let a := fun u : I => (r.raw u.val.i,u.val.j,(r.pool u.val.i).pull u.val.j u.val.z)
  let t := fun u : I => ((r.pool u.val.i).t:ℝ)+r.price u.val.i u.val.j
  let v := fun u : I => port (d u.val.i) b u.val.j
  have z (u : I) : CutInput.Fits solver C (v u) (a u).2.2 (t u) :=
    (h u.val.i).step b u.val.j u.val.lt _ u.val.tested u.property
  have x := Fixed.var (F:=F) (X:=Handles F × ℕ × Mem F)
  have m := (x.fst.snd.get (x.fst.fst.snd.get x.snd.fst)).pair x.snd.snd
  exact (m.paid a (fun i => (z i).one)).seq (CutInput.paid_reply v (fun i => (a i).2.2) z)

theorem paid_both (h : ∀ i, Ready solver C (d i) (k₀ i)) (e : 0 < δ) :
    let r := requests solver d k₀
    Paid F ((r true).batch.joint (r false).batch (fun i => contacts (d i)))
      (fun i => choice solver (d i))
      ((r true).batch.bothTime (r false).batch (9/4+δ)) := by
  let r := requests solver d k₀
  have w : (r true).Setup (r false) (fun i => contacts (d i)) := fun i => (h i).init
  have b (a : Bool) : Fixed F (fun _ : Pool F × Handles F => (r a).emptyId) :=
    (Fixed.bit false).empty
  exact (w.criteria (square_product F δ e) (by linarith)).paid
    ((r true).fixed (b _)) ((r false).fixed (b _))
    ((r true).calls (b _) (runs h _) (fun i => (w i).lt))
    ((r false).calls (b _) (runs h _) (fun i => (w i).rt))

/-! D.3. Physical preparation costs for a single two-pass substitution including every slot and returned mask. -/
structure Room (δ : ℝ) (q : Task F) (w : Mem ℝ) (t : ℝ) : Prop where
  limit : ∀ b, Deck.Limit (board q) b t
  area : ((board q).t true:ℝ)*(board q).t false ≤ t
  fee : ∀ b, WideChoice.tariff (9/4+δ) ((board q).n b) ((board q).t b) +
    ∑ j : Fin ((board q).n b), price q w b j.val ≤ t
  mask : (q.2.1:ℝ)*(((board q).n true:ℝ)+1) ≤ t

theorem paid_joint (h : ∀ i, Room δ (d i) (k₀ i) (T i)) (solver : Book.Solver F) :
    let r := requests solver d k₀
    Paid F d ((r true).batch.joint (r false).batch (fun i => contacts (d i))) T := by
  have v : Paid F d d T := .input
  have out := v.fst.fst.seq (paid_deck (fun i => (d i).1.1) (fun i => (h i).limit true))
  have matrix := v.fst.seq (paid_grid _ _ (fun i => (h i).limit) (fun i => (h i).area))
  have pool := fun b => out.seq (Deck.paid_pool _ (fun i => (h i).limit b))
  have head := fun b => out.seq (Deck.paid_heads _ (fun i => (h i).limit b))
  let r := requests solver d k₀
  have side (b) : Paid F d ((r b).batch.side) T :=
    (pool b).fst.snd.pair ((pool b).snd.fst.pair
      (((pool b).pair ((head b).pair v.snd.snd)).pair (pool b).snd.snd.snd.snd.snd))
  exact (pool true).fst.fst.pair (matrix.pair ((side true).pair (side false)))

/-! D.3. Preparation, test, the solver's two passes, and support extraction execute in one bounded program. -/
theorem paid_commit (h : ∀ i, Room δ (d i) (k₀ i) (T i))
    (v : ∀ i, Ready solver C (d i) (k₀ i)) (e : 0 < δ) :
    Paid F d (fun i => commit solver (d i)) T := by
  let r := requests solver d k₀
  have l : ∀ i, ((r true).batch.bothTime (r false).batch (9/4+δ)) i ≤ (3:ℕ)*(T i) := by
    intro i
    have t : ∀ b, (r b).batch.work (9/4+δ) i ≤ T i := (h i).fee
    have a : ((r true).batch.t i:ℝ)*(r false).batch.t i ≤ T i := (h i).area
    unfold Batch.bothTime
    push_cast
    linarith [t true,t false]
  have p := (paid_joint h solver).seq ((paid_both v e).grow 3 l)
  have u : Paid F d d T := .input
  have count := u.fst.fst.seq (paid_deck (fun i => (d i).1.1) (fun i => (h i).limit true))
  have names := count.seq (Deck.paid_heads _ (fun i => (h i).limit true))
  exact (u.snd.fst.pair (names.fst.pair p)).seq (Pool.paid_collect _ _ _
    (fun i => ((h i).limit true).one) (fun i => (h i).mask))

/-! D.3. The two-pass program uses one slot on each side per deferred leaf, and at most two additional row candidates per leaf. -/
def rows (c : Directory) : Finset ℕ :=
  (range c.1).filter fun i => rowAt c i

theorem Layout.slots (r : Layout c h L p s) (o : Outside c A D) (b : Bool) :
    (deck c).n b = Fintype.card V := by
  have t := r.labels.square (r.display o) ((r.contents F).regular A)
  have g := Fintype.card_congr (r.labels.combined t)
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_sum,Fintype.card_fin] at g
  cases b <;> omega

theorem Layout.tall (r : Layout c h L p s) :
    (deck c).t true ≤ (rows c).card + Fintype.card V + (deck c).n true := by
  let U := univ.image fun i => (h i).val
  have b : U.card ≤ Fintype.card V := card_image_le.trans_eq card_univ
  refine (r.unique.count (S:=rows c ∪ U) ?_).trans
    (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add_left b _)) _)
  intro j s d
  obtain ⟨u,t,y⟩ := Deck.row_of_tail s d
  let k := (deck c).pos true j
  change (deck c).flex k = true at y
  rw [(fields u).2.2.1] at y
  have a : k < c.1 := of_decide_eq_true (Bool.and_eq_true_iff.mp y).1
  refine mem_union.mpr ?_
  cases q : special c k with
  | false =>
    left
    rw [(fields u).2.1] at t
    change color c k = true at t
    rw [color,ite_eq_right (by simp [q]),main,ite_eq_left a] at t
    exact mem_filter.mpr ⟨mem_range.mpr a,t⟩
  | true =>
    right
    have e : k < N := a.trans_eq r.length
    obtain ⟨i,z⟩ := (r.used ⟨k,e⟩).mp (Bool.and_eq_true_iff.mp q).2
    exact mem_image.mpr ⟨i,mem_univ _,congrArg Fin.val z⟩

end

end

end

end

end Blocks
end

end NR53.Wedge.Spin.Deferred
