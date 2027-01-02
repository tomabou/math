import NR15.Tier.LaOffer
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}

open NR53.Wedge.Spin.Deferred.Blocks
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ} {δ : ℝ}
variable {solver : Book.Solver F} {C m W : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}
variable {q : Blocks.Task F} {w : Mem ℝ}

section
structure Stored (δ : ℝ) (W : ℕ) (q : Blocks.Task F) (w : Mem ℝ)
    (h : V → Fin N) (L : V → Set (Fin N)) (p s : V → Fin N → ℤ)
    (Q : V → Tagged F (Fin N) (Fin m)) (A : Form F (Fin N → F)) : Prop where
  positions : Layout q.1.1 h L p s
  outside : Outside q.1.1 A q.1.2
  count : q.2.1 = m
  visit : ∀ i, let y := q.2.2 (h i).val
    ∃ (P : Tagged F (Fin N) (Fin m)), ∃ R S p₀ s₀ a l M Z G,
      Issued y P R (L i) S p₀ s₀ a (h i) l M Z G ∧
      p i = switch a p₀ ∧ s i = switch a s₀ ∧ Q i = sent P p₀ s₀ a (h i) M Z G ∧
      y.1.1.charge + Mid.balance (9/4+δ) R ≤ w (h i).val ∧ 64*R.N ≤ W

namespace Stored
variable (r : Stored δ W q w h L p s Q A) (e : Book.Double.Solves δ solver C)
include r e

theorem supplies : Supplies (board q) (Blocks.mark h) h L p s (callback Q) (Blocks.ask solver q) := by
  intro b j _ i v z
  change (h i).val = (board q).atSlot b j at v
  obtain ⟨P,R,S,p₀,s₀,a,l,M,Z,G,k,u,t,y,_⟩ := r.visit i
  simp only [Blocks.ask,port,callback,← v,u,t,y]
  exact k.answer e

theorem run [Nonempty V] :
    Proper ((board q).pool true F) ((board q).pool false F) (contacts q)
      noneChosen noneChosen (Blocks.ask solver q true) (Blocks.ask solver q false) :=
  r.positions.proper r.outside (r.supplies e)

end Stored

end


theorem Stored.test (r : Stored δ W q w h L p s Q A)
    (e : Book.Double.Solves δ solver C) (a : 0 < δ) (d : j < (board q).n b)
    {z : Mem F}
    (t : Substitute.value ((board q).t b) j ((board q).pool b F).o z
      ((board q).pool b F).start = 1)
    (n : ((board q).pool b F).needs j z = true) :
    CutInput.Fits solver C (port q b j) (((board q).pool b F).pull j z)
      (price q w b j +
        Recovery.Upper.stake (9/4+δ) W
          (chosen q.2.1 (Blocks.ask solver q b j (((board q).pool b F).pull j z)).2.2).card) := by
  have u : (board q).active b j = true :=
    (Deck.allowed F d).symm.trans (Bool.and_eq_true_iff.mp n).1
  obtain ⟨i,v⟩ := r.positions.lookup d u
  have k := ((r.positions.contents F).block d v).test t
  change (h i).val = (board q).atSlot b j at v
  obtain ⟨P,R,S,p₀,s₀,b₀,l,M,Z,G,x,f,g,_,v₀⟩ := r.visit i
  rw [f,g] at k
  unfold Blocks.ask
  rw [r.count,port,price,ite_eq_left u,← v]
  exact x.fits e a k.1 k.2
    (v₀.1.trans (le_max_right _ _)) v₀.2

/-! D.3. The certified input gives both the outgoing mask statement and all bounds needed by the program. -/
structure Ready (δ : ℝ) (W : ℕ) (solver : Book.Solver F) (C : ℕ) (q : Blocks.Task F) (w : Mem ℝ) : Prop where
  init : Proper ((board q).pool true F) ((board q).pool false F) (contacts q)
    noneChosen noneChosen (Blocks.ask solver q true) (Blocks.ask solver q false)
  step : ∀ (b : Bool) j, j < (board q).n b → ∀ z,
    Substitute.value ((board q).t b) j ((board q).pool b F).o z ((board q).pool b F).start = 1 →
    ((board q).pool b F).needs j z = true →
    CutInput.Fits solver C (port q b j) (((board q).pool b F).pull j z)
      (price q w b j +
        Recovery.Upper.stake (9/4+δ) W
          (chosen q.2.1 (Blocks.ask solver q b j (((board q).pool b F).pull j z)).2.2).card)

theorem Stored.ready [Nonempty V] (r : Stored δ W q w h L p s Q A)
    (e : Book.Double.Solves δ solver C) (d : 0 < δ) : Ready δ W solver C q w :=
  ⟨r.run e,fun _ _ t _ => r.test e d t⟩

end NR53.Wedge.Spin.Deferred.Thaw
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}

open NR53.Wedge.Spin.Deferred.Blocks
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ} {δ : ℝ}
variable {solver : Book.Solver F} {C m W : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}
variable {q : Blocks.Task F} {w : Mem ℝ}

open Branch
variable {d : J → Blocks.Task F} {k₀ : J → Mem ℝ} {u : J → ℕ}


abbrev Reply (F : Type) := Recovery.Labels.Return F
abbrev Probe (F : Type) := CutInput F × Mem F
abbrev RequestData (F : Type) := Blank.Box (Blocks.Task F) (Probe F)

def holder (F : Type) [Field F] [DecidableEq F] : Branch.Blank F Ids := .pair .nat (.mem .nat)

def cutBlank (F : Type) [Field F] [DecidableEq F] : Branch.Blank F (CutInput F) :=
  let amount : Branch.Blank F ℤ := ⟨0,Fixed.int 0⟩
  let sparse : Branch.Blank F (SparseMap F) :=
    .pair (.pair (holder F) amount.mem) (.pair (holder F) (.mem (.mem .nil)))
  .pair (.pair sparse .nat) (Recovery.Labels.nameBlank Book.empty)

def taskBlank (F : Type) [Field F] [DecidableEq F] : Branch.Blank F (Blocks.Task F) :=
  let z : Branch.Blank F Blocks.Directory :=
    .pair .nat (.pair (.mem .bit) (.pair (.mem .nat) (.pair (.mem .bit) (.mem .bit))))
  .pair (.pair z (.mem (.mem .nil))) (.pair .nat (.mem (cutBlank F)))

def handlesBlank (F : Type) [Field F] [DecidableEq F] : Branch.Blank F (Handles F) :=
  .pair (holder F) (.mem (cutBlank F))

def probeBlank (F : Type) [Field F] [DecidableEq F] : Branch.Blank F (Probe F) :=
  .pair (cutBlank F) (.mem .nil)

def begin (q : Blocks.Task F) : RequestData F := (true,q,(probeBlank F).val)
def finish (z : Probe F) : RequestData F := (false,(taskBlank F).val,z)
def pulse (q : Blocks.Task F) := q.1.1.1 + 4

theorem fixed_begin : Fixed F (fun q : Blocks.Task F => (begin q,pulse q)) :=
  ((Fixed.bit true).pair (Fixed.var.pair (probeBlank F).fixed)).pair
    (Fixed.var.fst.fst.fst.inc (.num _))

theorem fixed_finish : Fixed F (fun z : Probe F => finish z) :=
  (Fixed.bit false).pair ((taskBlank F).fixed.pair Fixed.var)

theorem fixed_request : Fixed F (fun x : Handles F × ℕ × Mem F =>
    finish (x.1.2 (x.1.1.2 x.2.1),x.2.2)) := by
  have a := Fixed.var (F:=F) (X:=Handles F × ℕ × Mem F)
  exact ((a.fst.snd.get (a.fst.fst.snd.get a.snd.fst)).pair a.snd.snd).seq fixed_finish

def point (solver : Book.Solver F) (a : Probe F) (t : ℝ) :
    Request (RequestData F) (Reply F) :=
  ⟨finish a,a.1.reply solver a.2,0,t⟩

abbrev Cases (solver : Book.Solver F) (C : ℕ) :=
  {a : Probe F × ℝ // CutInput.Fits solver C a.1.1 a.1.2 a.2}

def leaf (solver : Book.Solver F) (C : ℕ) (a : Cases solver C) :=
  point solver a.val.1 a.val.2

theorem paid_leaf (solver : Book.Solver F) (C : ℕ) :
    Paid F (fun a => (leaf solver C a).arg) (fun a => (leaf solver C a).val)
      (fun a => (leaf solver C a).time) :=
  Paid.input.snd.snd.seq (CutInput.paid_reply (solver:=solver) (C:=C) (T:=fun a : Cases solver C => a.val.2) (fun a => a.val.1.1)
    (fun a => a.val.1.2) (fun a => a.property))

theorem edge (e : 2 < 9/4+δ) (h : ∀ i, Ready δ (u i) solver C (d i) (k₀ i))
    (b : Bool) (r : J → Request (RequestData F) (Reply F)) :
    (requests solver d k₀ b).Driven (Set.range (Sum.elim r (leaf solver C)))
      (fun _ => 1) (Recovery.Upper.surcharge F e (fun i => (d i).2.1) u) := by
  let q := requests solver d k₀ b
  let I := {a : q.batch.Call // q.live a}
  let x (a : I) : Probe F := (port (d a.val.i) b a.val.j,(q.askChild a.val).2.2)
  let t (a : I) := q.price a.val.i a.val.j +
    (Recovery.Upper.surcharge F e (fun i => (d i).2.1) u).leaf a.val
  have f (a : I) : CutInput.Fits solver C (x a).1 (x a).2 (t a) := by
    dsimp only [t]
    rw [Recovery.Upper.actual_stake e a.val a.property]
    exact (h a.val.i).step b a.val.j a.val.lt _ a.val.tested a.property
  refine ⟨fun a : I => point solver (x a) (t a),
    fun a => ⟨⟨.inr ⟨(x a,t a),f a⟩,rfl⟩,by exact Nat.zero_lt_one,le_rfl⟩,?_,?_⟩
  · exact fixed_request.paid _ ((Requests.frame_ok (q:=q) (fun i =>
      (if z : b then by subst b; exact (h i).init.lt else by
        have p := Bool.eq_false_iff.mpr z
        subst b
        exact (h i).init.rt))).pull (fun a : I => a.val))
  exact Paid.input.snd

end NR53.Wedge.Spin.Deferred.Thaw
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}

open NR53.Wedge.Spin.Deferred.Blocks
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ} {δ : ℝ}
variable {solver : Book.Solver F} {C m W : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}
variable {q : Blocks.Task F} {w : Mem ℝ}

open Branch
variable {d : J → Blocks.Task F} {k₀ : J → Mem ℝ} {u : J → ℕ}

variable {B : J → ℝ}

structure Space (q : Blocks.Task F) (t : ℝ) : Prop where
  limit : ∀ b, Deck.Limit (board q) b t
  area : ((board q).t true:ℝ)*(board q).t false ≤ t
  mask : (q.2.1:ℝ)*(((board q).n true:ℝ)+1) ≤ t
  enough : (board q).n true ≤ q.1.1.1

theorem join_cost (k₀ : J → Mem ℝ) (h : ∀ i, Space (d i) (T i)) (solver : Book.Solver F) :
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



def blankTags : Pool.Tags := ((0,0),fun _ => 0)

theorem enter (k₀ : J → Mem ℝ) (solver : Book.Solver F) (h : ∀ i, Space (d i) (T i)) :
    let r := requests solver d k₀
    Paid F (fun i => begin (d i)) ((r true).input (r false)
      (fun i => contacts (d i)) (fun _ => 0) (fun _ => 0) (fun _ => blankTags)) T := by
  have u : Fixed F (fun _ : RequestData F => ((0,0,blankTags) : ℕ × ℕ × Pool.Tags)) :=
    ((Fixed.num 0).pair ((Fixed.num 0).pair (((Fixed.num 0).pair (.num 0)).pair (Fixed.num 0).empty)))
  have a (i) := (h i).limit true
  exact (Paid.input.snd.fst.seq (join_cost k₀ h solver)).pair
    (u.paid _ (fun i => (a i).one))

def outcome (solver : Book.Solver F) (q : Blocks.Task F) : Reply F :=
  (0,fun _ => 0,commit solver q)

theorem retire (k₀ : J → Mem ℝ) (solver : Book.Solver F) (h : ∀ i, Space (d i) (T i)) :
    let r := requests solver d k₀
    Paid F (fun i => (begin (d i),(r true).answer (r false)
      (fun i => contacts (d i)) (fun _ => 0) (fun _ => 0) (fun _ => blankTags) i))
      (fun i => outcome solver (d i)) T := by
  let r := requests solver d k₀
  let a := fun i => (begin (d i),(r true).answer (r false)
    (fun i => contacts (d i)) (fun _ => 0) (fun _ => 0) (fun _ => blankTags) i)
  have u := Paid.input (F:=F) (a:=a) (T:=T)
  have k := u.fst.snd.fst.fst.fst.seq
    (paid_deck (fun i => (d i).1.1) (fun i => (h i).limit true))
  have f := k.seq (Deck.paid_heads _ (fun i => (h i).limit true))
  have b : Budget T := fun i => ((h i).limit true).one
  have p := ((u.fst.snd.fst.snd.fst.pair (f.fst.pair u.snd.fst))).seq
    (Pool.paid_collect _ _ _ b (fun i => (h i).mask))
  exact ((Fixed.lit 0).paid a b).pair (((Fixed.lit 0).empty.paid a b).pair p)

def parent (solver : Book.Solver F) (q : Blocks.Task F) (w : ℝ) :
    Request (RequestData F) (Reply F) := ⟨begin q,outcome solver q,q.1.1.1+3,w⟩

structure Limit (δ : ℝ) (solver : Book.Solver F) (C : ℕ) (q : Blocks.Task F)
    (w : Mem ℝ) (W : ℕ) (t b : ℝ) : Prop where
  space : Space q t
  setup : Ready δ W solver C q w
  time : ((board q).t true:ℝ)*(board q).t false +
      WideChoice.tariff (9/4+δ) ((board q).n true) ((board q).t true) +
      WideChoice.tariff (9/4+δ) ((board q).n false) ((board q).t false) +
      Pool.work (9/4+δ) ((board q).pool true F) ((board q).pool false F) 0 ≤ t
  amount : Batch.load (9/4+δ) * t +
      ((∑ j : Fin ((board q).n true), price q w true j.val) +
       ∑ j : Fin ((board q).n false), price q w false j.val) +
      Recovery.Upper.unitFee (9/4+δ) * W *
        Pool.charges q.2.1 ((board q).n true) ((board q).n false) (choice solver q)
        (excess ((9/4+δ)-1)) ≤ b

end NR53.Wedge.Spin.Deferred.Thaw
end

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Thaw
open Matrix Finset Module Skew Substitute Substitute.Pool Cofactor NR53.Wedge.Recover
open NR53.Recovery NR53.Recovery.Deck
variable {F V : Type} [Field F] [Fintype V] [DecidableEq V] {x : Deck}
  {N j k : ℕ} {b : Bool} {f : V × Bool → ℕ} {μ : Mem (Body F (Fin N) V)}
  {P : V → IDs → FamilyOut F (Fin N)} {h : V → Fin N}
  {A : Form F (Fin N → F)} {g : Bool → Child F IDs} {i : V}
  {p s : V → Fin N → ℤ} {L : V → Set (Fin N)} {D : Grid F}

open NR53.Wedge.Spin.Deferred.Blocks
variable [DecidableEq F] {J : Type*} {X : Type} {T : J → ℝ} {δ : ℝ}
variable {solver : Book.Solver F} {C m W : ℕ} {Q : V → Tagged F (Fin N) (Fin m)}
variable {q : Blocks.Task F} {w : Mem ℝ}

open Branch
variable {d : J → Blocks.Task F} {k₀ : J → Mem ℝ} {u : J → ℕ}

variable {B : J → ℝ}

theorem paid (e : 0 < δ) (t : ∀ i, Limit δ solver C (d i) (k₀ i) (u i) (T i) (B i)) :
    Paid F d (fun i => commit solver (d i)) B := by
  let q := requests solver d k₀
  let g := fun i => contacts (d i)
  let r := fun i => parent solver (d i) (B i)
  have a : 2 < 9/4+δ := by linarith
  let f := Recovery.Upper.surcharge F a (fun i => (d i).2.1) u
  have y : ∀ i, Ready δ (u i) solver C (d i) (k₀ i) := fun i => (t i).setup
  have level (i : J) : 1 + 1 + Nat.clog 2 ((q true).pool i).n < (r i).height := by
    change 1 + 1 + Nat.clog 2 ((board (d i)).n true) < (d i).1.1.1+3
    have b := (t i).space.enough
    have c : Nat.clog 2 ((board (d i)).n true) ≤ (d i).1.1.1 :=
      Nat.clog_le_of_le_pow (b.trans (Nat.lt_two_pow_self).le)
    omega
  have bound (i : J) : Batch.load (9/4+δ) * T i +
      ((q true).batch.sumFee i + (q false).batch.sumFee i) +
      (q true).reserve (q false) g f f i ≤ (r i).time := by
    dsimp only [f]
    rw [Recovery.Upper.joint_stake]
    exact (t i).amount
  have h : ∀ i, Space (d i) (T i) := fun i => (t i).space
  have stage : (q true).Stage (q false) g (fun _ => 0) (fun _ => 0)
      (fun _ => blankTags) (9/4+δ) r (fun _ => 1) T := by
    refine ⟨fun i => (y i).init,enter k₀ solver h,retire k₀ solver h,
      fun i => (t i).time,level,?_⟩
    intro i
    exact (le_add_of_nonneg_right (Requests.reserve_nn _)).trans (bound i)
  have tree : (q true).MeasuredTree (q false) g (fun _ => 0) (fun _ => 0)
      (fun _ => blankTags) (9/4+δ) r (fun _ => 1) T (leaf solver C) Prod.fst f f :=
    ⟨stage,bound,Fixed.var.fst,fun _ => rfl,fun _ => rfl,
      fun c => c.property.one,paid_leaf solver C,(Fixed.bit false).empty,
      (Fixed.bit false).empty,edge a y true r,edge a y false r⟩
  have w := tree.paid (square_product F δ e) a (handlesBlank F) (handlesBlank F)
    (.mem .bit) ((taskBlank F).box (probeBlank F)) Recovery.Labels.valBlank
    (fun i : J => .inl i) (fun i => pulse (d i)) (fun _ => Nat.lt_succ_self _)
  have b : Budget B := fun i => tree.budget (square_product F δ e) a (.inl i)
  exact ((fixed_begin.paid d b).seq w).snd.snd

end NR53.Wedge.Spin.Deferred.Thaw

