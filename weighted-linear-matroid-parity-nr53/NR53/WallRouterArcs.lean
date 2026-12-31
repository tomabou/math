import NR53.WallLanes
import NR53.ReelIndex
import NR53.WallWiringHide
import NR53.WallSignalCost
import NR53.ReelFilter
import NR53.ReelRange

/-! Sparse placement in a two-dimensional array. A representative is a position using its key. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join
open NR53.Shell (addr)
open UMP.Shell.Border

namespace Router
variable (a : Router F) {i j : ℕ}

def names := tab 0 (2*a.m+2) (numberAt a)
def reps := Reel.scatter 0 (numberAt a) id (List.range (2*a.m+2))
def value (e : Arc) := a.signal (a.reps e.1) (a.reps e.2)
def place (l : List Arc) : Grid F := l.foldr (fun e v => Reel.store2 v e.1 e.2 (a.value e))
    (fun _ _ => 0)
def grid := a.place a.arcs

omit [DecidableEq F] in
theorem placed (l : List Arc) (i j : ℕ) :
    a.place l i j = if (i,j) ∈ l then a.value (i,j) else 0 := by
  induction l with
  | nil => simp [place]
  | cons e l ih =>
    rcases e with ⟨u,v⟩
    change Reel.store2 (a.place l) u v (a.value (u,v)) i j = _
    by_cases g : i = u
    · subst u
      by_cases h : j = v
      · subst v;simp [Reel.store2]
      · simp [Reel.store2,store,h,ih]
    · simp [Reel.store2,store,g,ih]

omit [Field F] [DecidableEq F] in
theorem found (l : List ℕ) (k : ℕ) (h : ∃ i ∈ l, numberAt a i = k) :
    ∃ i ∈ l, numberAt a i = k ∧ Reel.scatter 0 (numberAt a) id l k = i := by
  induction l with
  | nil => simp at h
  | cons v l ih =>
    rw [Reel.scatter]
    by_cases e : numberAt a v = k
    · exact ⟨v,List.mem_cons_self,e,by rw [e,store_same];rfl⟩
    rw [store_other _ _ (Ne.symm e)]
    obtain ⟨u,m,p⟩ := h
    obtain ⟨w,n,q,r⟩ := ih ⟨u,(List.mem_cons.mp m).resolve_left (by rintro rfl;contradiction),p⟩
    exact ⟨w,List.mem_cons_of_mem _ n,q,r⟩

end Router

/-! The compiled signal evaluates the actual restricted alternating form, including forced entries of both signs and zeros at all excluded positions. -/
namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val
namespace Wiring
variable {d} (w : d.Wiring)
local notation "λ₀" => lookupTip d.s d.Z d.t d.a d.H

section
variable {x y : d.V}
local notation "B₀" => owner d.rows
local notation "S₀" => Records.Plan.step d.rows
local notation "π₀" => UMP.Shell.Chain.project (owner d.rows)
local notation "χ₀" => collapseKey d.rows
open Matrix

abbrev original (d : Task F) := Cuts.alt (Matrix.of (tightTable d.s d.Z d.t d.a d.P))

theorem product (x y : d.V) :
    Router.contact w.raw (addr x) (addr y) =
    d.unmasked x ⬝ᵥ ((original d) *ᵥ d.unmasked y) := by
  let B := original d
  have e (i j : (Δ)) (a : Both d.s d.Z d.t d.a i) (b : Both d.s d.Z d.t d.a j) :
      skew d.w (coord HI.ident i) (coord HI.ident j) = B i j := by
    rw [d.order.ready.form a b]
    cases i <;> cases j <;> rfl
  change sample (w.V (addr x)) (fun i => sample (w.V (addr y)) (skew d.w i)) = _
  rw [w.coordinate x _ (fun i => ∑ j, d.unmasked y j * B i j)
    (fun i a => w.coordinate y _ (B i) (fun j b => e i j a b))]
  apply sum_congr rfl
  intro i _
  congr 1
  apply sum_congr rfl
  intro j _
  exact mul_comm _ _

theorem mask (x : d.V) :
    ((π₀) x = .inr (.inr false)) ↔ x = start d := by
  rcases x with i|i|(_|_) <;> simp [UMP.Shell.Chain.project,start,Probe.anchor]

theorem off (p : x ≠ stop d) : (π₀) x ≠ Static.Join.probe d.rows := by
  rcases x with i|i|(_|_) <;> first | exact p.elim rfl | simp [UMP.Shell.Chain.project,Static.Join.probe] at *

theorem numeric_value (p : x ≠ stop d) (q : y ≠ stop d)
    (e : UMP.Shell.Chain.later (S₀) x = false) (f : UMP.Shell.Chain.later (S₀) y = false) :
    numeric d.s d.Z d.t d.a d.H d.P d.rows 0 0 ((π₀) x) ((π₀) y) =
      if clash (λ₀) ((χ₀) ((π₀) x)) ((χ₀) ((π₀) y)) then 0
      else Router.contact w.raw (addr x) (addr y) := by
  rw [numeric_contact _ _ _ _ _ _ _ _ _ _ _ (off p) (off q),
    projected_column d.c d.cut d.inside e,projected_column d.c d.cut d.inside f,w.product]

theorem signal (x y : d.V) :
    Router.signal w.raw (addr x) (addr y) = d.M x y := by
  rw [Router.signal,w.final_test,w.final_test]
  by_cases p : x = stop d
  · subst x
    simp [stop,d.row]
  by_cases q : y = stop d
  · subst y
    simp [stop,d.col]
  rw [decide_eq_false p,decide_eq_false q,w.extra,w.extra,w.forced_eq,w.forced_eq,
    w.entrance_pin,w.entrance_pin,w.start_test,w.start_test,w.deny]
  unfold M
  rw [ordinaryTable_eq _ _ _ _ _ _ _ 0]
  simp only [expandedTest,physical,expanded,installPin,Matrix.of_apply,Bool.false_or,
    Bool.false_eq_true,ite_false,decide_eq_true_eq,mask]
  cases e : UMP.Shell.Chain.later (S₀) x <;>
    cases f : UMP.Shell.Chain.later (S₀) y <;>
      simp only [Bool.false_eq_true,ite_true,ite_false]
  rw [w.numeric_value p q e f]

/-! The ordinary contribution between two body positions belongs to one of the two opposite-side lists. A nonzero excludes same-owner exits and forces complementary levels. -/
section
variable {i j : Fin d.m} {b c : Bool}

theorem opposite (ne : (d.rows.get i).owner ≠ (d.rows.get j).owner)
    (p : Router.contact w.raw (addr (endAt d i b)) (addr (endAt d j c)) ≠ 0) :
    (w.key (endAt d i b),w.key (endAt d j c)) ∈ w.raw.joined ∨
    (w.key (endAt d j c),w.key (endAt d i b)) ∈ w.raw.joined := by
  rw [w.product] at p
  obtain ⟨x,_,m⟩ := exists_ne_zero_of_sum_ne_zero p
  obtain ⟨u,q⟩ := mul_ne_zero_iff.mp m
  obtain ⟨y,_,m⟩ := exists_ne_zero_of_sum_ne_zero q
  obtain ⟨f,v⟩ := mul_ne_zero_iff.mp m
  have g := Cuts.different f
  cases l : Cuts.side x <;> cases r : Cuts.side y <;> try exact (g (l.trans r.symm)).elim
  · exact Or.inr (w.connected v r u l ne.symm)
  · exact Or.inl (w.connected u l v r ne)

def early (d : Task F) (i : Fin d.m) (b : Bool) := b = false → (d.rows.get i).index = 1

theorem early_of (e : UMP.Shell.Chain.later (S₀) (endAt d i b) = false) :
    early d i b := by
  rintro rfl
  have h : decide ((d.rows.get i).index - 1 ≠ 0) = false := e
  have p := table_pos d.c d.cut (member i)
  have y := not_not.mp (of_decide_eq_false h)
  omega

theorem port_key (i : Fin d.m) (b : Bool) :
    (χ₀) ((π₀) (endAt d i b)) = .inl ((d.rows.get i).owner,b) := by
  cases b <;> rfl

theorem port_level (i : Fin d.m) (b : Bool) :
    d.slots (endAt d i b) = (Stream.Bands.port (d.rows.get i,b)).grade := by
  cases b <;> rfl

theorem apart (e : UMP.Shell.Chain.later (S₀) (endAt d i b) = false)
    (f : UMP.Shell.Chain.later (S₀) (endAt d j c) = false)
    (p : Router.deny w.raw (addr (endAt d i b)) (addr (endAt d j c)) = false)
    (nz : d.M (endAt d i b) (endAt d j c) ≠ 0) :
    (d.rows.get i).owner ≠ (d.rows.get j).owner := by
  have l (i : Fin d.m) := (table_bounded d.basis d.good d.bound d.hit d.cut
    d.valid (member i)).2.2.2.2
  rw [w.deny,port_key,port_key] at p
  have z := d.tight (2*d.h+1) _ _ nz
  exact different_owner d.c d.cut (member i) (member j) (l i) (l j) (early_of e) (early_of f) p
    (by rw [← port_level,← port_level];exact z)

/-! The union of the three enumerated lists covers the entire nonzero pattern. Test rows vanish, and the anchor is charged separately. -/
theorem wire (h : Router.follow w.raw (addr x) (addr y) = true) :
    (w.key x,w.key y) ∈ w.raw.arcs := by
  rw [w.forced_eq] at h
  rcases x with i|i|a <;> rcases y with j|j|b <;> try contradiction
  obtain ⟨l,r⟩ := of_decide_eq_true h
  have a := table_pos d.c d.cut (member i)
  have b := table_pos d.c d.cut (member j)
  change (d.rows.get j).index-1+1 = (d.rows.get i).index-1 at r
  have p : w.key (.inl i) = nextAt w.raw j.val := by
    rw [w.enter]
    have f : w.id i = w.id j := congrArg w.t.key l.symm
    rw [f,show (d.rows.get i).index = (d.rows.get j).index+1 by omega]
    change _ = stem d.n (w.t.items (location d.m j.val)).1
      ((w.t.items (location d.m j.val)).2.1+1)
    rw [location,ite_eq_left j.isLt,w.t.first,w.t.second];rfl
  rw [p,w.exit]
  exact w.raw.swap (w.raw.from_wire j.isLt)

theorem not_root (i : Fin d.m) (b : Bool) :
    Router.anchor w.raw (addr (endAt d i b)) = false := by
  rw [w.start_test]
  cases b <;> rfl

theorem covered (p : d.M (endAt d i b) (endAt d j c) ≠ 0) :
    (w.key (endAt d i b),w.key (endAt d j c)) ∈ w.raw.arcs := by
  have q := p
  rw [← w.signal,Router.signal,w.not_root,w.not_root] at q
  simp only [Bool.false_eq_true,ite_false] at q
  split at q
  · contradiction
  split at q
  · split at q
    · exact w.wire ‹_›
    · contradiction
  rename_i f
  split at q
  · split at q
    · exact w.raw.swap (w.wire ‹_›)
    · contradiction
  rename_i g
  split at q
  · contradiction
  split at q
  · contradiction
  split at q
  · contradiction
  rename_i no
  rw [w.extra] at f g
  have n := w.apart (Bool.eq_false_of_not_eq_true f) (Bool.eq_false_of_not_eq_true g)
    (Bool.eq_false_of_not_eq_true no) p
  exact (w.opposite n q).elim (fun h => w.raw.from_pair h)
    (fun h => w.raw.swap (w.raw.from_pair h))

theorem cover (x y : d.V) (p : d.M x y ≠ 0) :
    (w.key x,w.key y) ∈ w.raw.arcs := by
  have classify (x : d.V) (h : x ≠ stop d) :
      x = start d ∨ ∃ i b, x = endAt d i b := by
    rcases x with i|i|(_|_)
    · exact .inr ⟨i,false,rfl⟩
    · exact .inr ⟨i,true,rfl⟩
    · exact .inl rfl
    · exact (h rfl).elim
  have star (i : Fin d.m) (b : Bool) : (w.key (start d),w.key (endAt d i b)) ∈ w.raw.arcs := by
    rw [w.root]
    exact w.raw.from_root (within i b)
  rcases classify x (by rintro rfl;exact p (d.row _)) with rfl|⟨i,b,rfl⟩ <;>
    rcases classify y (by rintro rfl;exact p (d.col _)) with rfl|⟨j,c,rfl⟩
  · exact (p (by unfold M;rw [ordinaryTable_eq _ _ _ _ _ _ _ 0,expanded_diag])).elim
  · exact star _ _
  · exact w.raw.swap (star _ _)
  · exact w.covered p

end

end

/-! Reading any two representatives reproduces the entry for the requested pair, including omitted zero entries. -/
theorem room (x : d.V) : addr x < 2*d.m+2 := by
  rcases x with i|i|(_|_) <;> simp [addr] <;> omega

theorem named (x : d.V) : w.raw.names (addr x) = w.key x := tab_in _ _ (room x)

theorem represent (x : d.V) :
    ∃ y : d.V, w.raw.reps (w.key x) = addr y ∧ w.key y = w.key x := by
  obtain ⟨i,m,q,e⟩ := w.raw.found (List.range (2*d.m+2)) (w.key x)
    ⟨addr x,List.mem_range.mpr (room x),rfl⟩
  rw [← NR53.Shell.range] at m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
  exact ⟨y,e,q⟩

theorem truth (x y : d.V) : w.raw.value (w.key x,w.key y) = d.M x y := by
  obtain ⟨u,e,p⟩ := w.represent x
  obtain ⟨v,f,q⟩ := w.represent y
  change w.raw.signal (w.raw.reps (w.key x)) (w.raw.reps (w.key y)) = _
  rw [e,f,w.signal,(w.shared p v).1,(w.shared q x).2]

theorem grid_ok (x y : d.V) :
    w.raw.grid (w.raw.names (addr x)) (w.raw.names (addr y)) = d.M x y := by
  rw [w.named,w.named,Router.grid,w.raw.placed,w.truth]
  split
  · rfl
  · rename_i h;exact (not_not.mp (mt (w.cover x y) h)).symm

def surface : d.Surface where
  level := w.levels
  key := w.raw.names
  B := w.raw.grid
  arcs := w.raw.arcs
  graded := w.graded
  same := by intro x y h;rw [w.named,w.named] at h;exact w.equal h
  read := w.grid_ok
  complete := by intro x y h;rw [w.named,w.named];exact w.cover x y h
  unique := List.nodup_dedup _

def screen : d.Screen := ⟨w.surface,w.V,w.coordinate⟩
def book : ReplyBook F := ⟨d,w.screen,w.t⟩

end Wiring
end Task

/-! Linear work to group entries by physical side, compute representatives and emit the cross-owner pairs. -/
namespace Router
variable (a : Router F) {i j : ℕ}
open NR53.Apart
local notation "ι₀" => @id (Router F)

def cost : ℝ := (a.both.length:ℝ) + 2*a.m + 2
theorem budget : Budget (@cost F _ _) := by
  intro x;unfold cost;linarith [(Nat.cast_nonneg (α:=ℝ) x.both.length),
    (Nat.cast_nonneg (α:=ℝ) x.m)]

theorem twice : (↑(2*a.m):ℝ) ≤ a.cost := by
  unfold cost;push_cast;linarith [(Nat.cast_nonneg (α:=ℝ) a.both.length)]
theorem room : (↑(2*a.m+2):ℝ) ≤ a.cost := by
  unfold cost;push_cast;linarith [(Nat.cast_nonneg (α:=ℝ) a.both.length)]
theorem cap : (a.span.length:ℝ) ≤ a.cost := by simpa [span] using a.twice
theorem full : (a.both.length:ℝ) ≤ a.cost := by
  unfold cost;linarith [(Nat.cast_nonneg (α:=ℝ) a.m)]
theorem joined_cap : (a.joined.length:ℝ) ≤ a.cost := by
  apply le_trans _ a.full
  rw [a.count];exact_mod_cast (by omega : a.joined.length ≤ 2*(a.joined.length+3*a.m))
theorem lane_cap (b : Bool) : ((a.lane b).length:ℝ) ≤ a.cost :=
  (Nat.cast_le.mpr (a.lane_size b)).trans a.twice

theorem paid_span : Paid F ι₀ (fun a => Apart.ids a.span) cost :=
  (((Fixed.num 2).times Fixed.var.fst.fst.fst).paid _ budget).seq
    (Reel.paid_range (n := fun a => 2*a.m) budget twice)

set_option maxHeartbeats 650000 in
theorem paid_lane (b : Bool) : Paid F ι₀ (fun a => Apart.ids (a.lane b)) cost := by
  let z := Fixed.var (F := F) (X := Router F × ℕ)
  have s : Paid F ι₀ (fun a => Apart.ids (a.indices b)) cost :=
    Reel.filter (l := span) (f := fun _ => id) (m := fun a i => activeSide (a.vec i) b)
      budget cap paid_span (.num 0) (fixed_activeSide (fixed_vec z.fst z.snd) b) (fun _ _ _ => rfl)
  have q (a : Router F) : ((a.indices b).length:ℝ) ≤ cost a :=
    (Nat.cast_le.mpr (List.length_filter_le _ _)).trans a.cap
  have p : Paid F ι₀ (fun a => Apart.ids ((a.indices b).map (numberAt a))) cost :=
    Reel.map (D := fun _ : Router F => ℕ) (C := fun _ => ℕ) (a := ι₀) (l := fun a => a.indices b) (d := fun _ => 0) (f := fun _ => id)
      (e' := fun _ => id) (m := numberAt) budget q s (.num 0)
      (fixed_number z.fst z.snd) (fun _ _ _ => rfl)
  exact Reel.paid_dedup (a := ι₀) (l := fun a : Router F => (a.indices b).map (numberAt a)) budget
    (fun a => by rw [List.length_map]; exact q a) p (.num 0) (Fixed.var.pair (.num 0)) (fun _ _ e => (Prod.mk.inj e).1)

theorem paid_parent : Paid F ι₀ parent cost := by
  let z := Fixed.var (F := F) (X := Router F × ℕ)
  exact Reel.paid_scatter (l := span) (d := fun _ => 0) (f := fun _ => id)
    (b := numberAt) (g := ownerAt) budget cap paid_span (.num 0)
    (fixed_number z.fst z.snd) (fixed_owner z.fst z.snd) (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem paid_joined : Paid F ι₀ (fun a => edges a.joined) cost :=
  ((paid_parent.pair (paid_lane false)).pair (paid_lane true)).seq
    (Apart.paid parent (fun a => a.lane true) (fun a => a.lane false)
      budget (fun a => a.lane_cap false) (fun a => a.lane_cap true) joined_cap)

/-! Generating the symmetric sparse adjacency list. Repeated candidates are charged before deduplication. -/
theorem thin : (a.half.length:ℝ) ≤ a.cost := by
  apply le_trans _ a.full
  exact Nat.cast_le.mpr (by simp [both])
theorem small : (a.arcs.length:ℝ) ≤ a.cost :=
  (Nat.cast_le.mpr (List.dedup_sublist _).length_le).trans a.full

theorem paid_roots : Paid F ι₀ (fun a => edges a.roots) cost := by
  let z := Fixed.var (F := F) (X := Router F × ℕ)
  exact Reel.map (a := ι₀) (C := fun _ => Arc) (l := span) (d := fun _ => 0) (f := fun _ => id) (e' := fun _ => id)
    (m := fun a i => (2,numberAt a i)) budget cap paid_span ((Fixed.num 0).pair (.num 0))
    ((Fixed.num 2).pair (fixed_number z.fst z.snd)) (fun _ _ _ => rfl)

theorem paid_wires : Paid F ι₀ (fun a => edges a.wires) cost := by
  let z := Fixed.var (F := F) (X := Router F × ℕ)
  have q (a : Router F) : (a.m:ℝ) ≤ a.cost :=
    (Nat.cast_le.mpr (show a.m ≤ 2*a.m by omega)).trans a.twice
  have s : Paid F ι₀ (fun a => Apart.ids (List.range a.m)) cost :=
    (Fixed.var.fst.fst.fst.paid _ budget).seq (Reel.paid_range (n := m) budget q)
  exact Reel.map (a := ι₀) (C := fun _ => Arc) (l := fun a : Router F => List.range a.m) (d := fun _ => 0) (f := fun _ => id)
    (e' := fun _ => id) (m := fun a i => (4*i+1,nextAt a i))
    budget (fun a => by rw [List.length_range];exact q a) s ((Fixed.num 0).pair (.num 0))
    ((((Fixed.num 4).times z.snd).inc (.num 1)).pair (fixed_next z.fst z.snd))
    (fun _ _ _ => rfl)

theorem addLists (l r : Router F → List Arc) (q : ∀ a, ((l a).length:ℝ) ≤ cost a)
    (u : Paid F ι₀ (fun a => edges (l a)) cost) (v : Paid F ι₀ (fun a => edges (r a)) cost) :
    Paid F ι₀ (fun a => edges (l a ++ r a)) cost := by
  apply ((u.pair v).seq (Reel.paid_concat (fun a => edges (l a)) (fun a => edges (r a))
    budget (fun a => q a))).congr
  exact fun _ => Reel.concat_eq

theorem paid_half : Paid F ι₀ (fun a => edges a.half) cost := by
  apply addLists (fun a => a.joined ++ a.roots) wires _ 
    (addLists joined roots joined_cap paid_joined paid_roots) paid_wires
  intro a
  exact (Nat.cast_le.mpr (show (a.joined ++ a.roots).length ≤ a.half.length by
    simp only [half,List.length_append];omega)).trans a.thin

theorem paid_arcs : Paid F ι₀ (fun a => edges a.arcs) cost := by
  let z := Fixed.var (F := F) (X := Router F × Arc)
  have v : Paid F ι₀ (fun a => edges (a.half.map Prod.swap)) cost :=
    Reel.map (a := ι₀) (C := fun _ => Arc) (l := half) (d := fun _ => (0,0)) (f := fun _ => id) (e' := fun _ => id)
      (m := fun _ => Prod.swap) budget thin paid_half ((Fixed.num 0).pair (.num 0))
      (z.snd.snd.pair z.snd.fst) (fun _ _ _ => rfl)
  exact Reel.paid_dedup (a := ι₀) (l := both) budget full
    (addLists half (fun a => a.half.map Prod.swap) thin paid_half v)
    ((Fixed.num 0).pair (.num 0)) Fixed.var Function.injective_id

end Router

end NR53.Ladder.Wall
