import NR53.WallReplyPiece
import NR53.ShellLinear
import NR53.WallBoundsRead
import NR53.WallTariff

/-! A single program outputs every decoded candidate list. Each nonempty test pays for exactly the indices it emits. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace NR53.Ladder.Wall
open Finset UMP.HI UMP.HI.Reverse UMP.HI.PhaseLink UMP.HI.PhaseLink.Reduced
open UMP.HI.Face.Stair UMP.HI.Face.Stair.Layout UMP.Dictionary
open Bands Ordinary

section
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join

section
open NR53.Shell.Scene RayBasis
namespace ReplyBook
variable (z : ReplyBook F)

theorem paid_linear : Paid F raw block (linearFee (F := F)) := by
  have p : Paid F raw ready (linearFee (F := F)) := by
    have u := NR53.Shell.Request.paid_linear.pull (fun i : ReplyBook F => i.g.surface.request)
    exact ((Paid.input.fst.seq (u.mono upfront)).pair Paid.input.fst.snd).pair Paid.input.snd
  apply p.seq
  refine Paid.sumBoth (n := rounds) (base := fun _ => absent F)
    (f := fun z i => z.output (i+1)) (U := stageTime) 1 linear_min
    (fun i j _ => i.one_charge j) 1 ?_ Paid.input.fst.snd
    (fixed_absent.paid _ linear_min) paid_piece
  intro i
  rw [Nat.cast_one,one_mul]
  exact i.stage_sum

end ReplyBook
end

/-! One uniform program consumes the raw atlas, directory, wall number and earlier library. It returns a complete block, with the sum of the three actual work bounds. -/
section
open NR53.Shell (addr)
open UMP.Shell.Border

namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val
variable (K : d.Kid)
local notation "λ₀" => lookupTip d.s d.Z d.t d.a d.H
local notation "Φ" => wallKids d.s d.Z d.t d.a d.H
open Reel
local notation "L₀" => @job F _ _

abbrev routing := d.connection.raw
abbrev book := d.connection.book
def unitFee := d.fee + d.routing.cost + d.book.linearFee

theorem paid_m : Paid F L₀ (fun d => d.arranged.m) fee :=
  paid_sheets.fst.congr (fun d => d.length_eq.symm)

theorem paid_dimensions : Paid F L₀ (fun d => d.routing.1) fee := by
  let z := Fixed.var (F:=F) (X:=Job F)
  let w := z.fst.fst.fst
  let j := z.fst.snd
  have n : Paid F L₀ Task.n fee := ((fixed_numberReal w).paid _ funded).congr
    (fun d => d.order.number_real)
  have h : Paid F L₀ Task.h fee := ((fixed_clock w j).paid _ funded).congr
    (fun d => (d.order.where_at d.J).1.symm)
  have p : Paid F L₀ Task.p fee := ((fixed_rootLevel w j).paid _ funded).congr
    (fun d => d.root_at d.J)
  exact (paid_m.pair n).pair (h.pair (p.pair paid_limit))

theorem paid_routing : Paid F L₀ routing fee :=
  paid_dimensions.pair (Paid.input.fst.fst.fst.pair
    ((Paid.input.pair paid_sheets).seq paid_arrays))

theorem Wiring.book_out {D : Task F} (w : D.Wiring) : w.raw.out = w.book.raw := rfl

theorem paid_out : Paid F (routing (F:=F)) (fun d => d.book.raw) (fun d => d.routing.cost) := by
  exact ((Router.paid (F:=F)).pull (routing (F:=F))).congr fun d => d.connection.book_out

set_option maxHeartbeats 550000 in
theorem paid : Paid F L₀ solved unitFee := by
  have q : Paid F L₀ (fun d => d.book.raw) unitFee := by
    apply (paid_routing.mono (fun d => show d.fee ≤ d.unitFee from
      (le_add_of_nonneg_right (zero_le_one.trans (Router.budget d.routing))).trans
        (le_add_of_nonneg_right (zero_le_one.trans (ReplyBook.linear_min d.book))))).seq
    exact paid_out.mono (fun d =>
      (le_add_of_nonneg_left (zero_le_one.trans (funded d))).trans
        (le_add_of_nonneg_right (zero_le_one.trans (ReplyBook.linear_min d.book))))
  exact q.seq (((ReplyBook.paid_linear (F:=F)).pull (book (F:=F))).mono (fun d => le_add_of_nonneg_left
    (add_nonneg (zero_le_one.trans (funded d)) (zero_le_one.trans (Router.budget d.routing)))))

end Task

/-! A certified cost bound for a complete positive-wall visit, independent of the previous library contents. -/
section

def workAt {n r N : ℕ} (s : Selection n) (Z : Selection r)
    (t : UMP.HI.State (Node n r N) F) (a : ℕ) (H : Static.Wall n r N) :=
  tariff a (Static.capacity H) (wallKids s Z t a H).card (wallCells s Z t a H).card
    (HI.depth n r N)

namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val

abbrev sizeOfRow := d.arranged.m
abbrev logCost := Ratio.depth (2*(2*d.sizeOfRow+2))
def cost₀ := workAt d.s d.Z d.t d.a d.H
def localCosts := sumCosts d.a d.h d.b d.sizeOfRow d.cap d.Small.card
    d.routing.both.length d.routing.arcs.length d.logCost

theorem reply_eq (u : ReplyBook F) :
    u.linearFee = (((u.d.h+1)*(2*u.d.m+2)+u.g.surface.arcs.length +
      (u.d.b*((2*(2*u.d.m+2)+1)*Ratio.depth (2*(2*u.d.m+2))) +
      2*(2*u.d.m+2)*(u.d.b+1)):ℕ):ℝ) := by
  change (((u.d.h+1)*(2*u.d.m+2)+u.g.surface.arcs.length:ℕ):ℝ) +
      ((u.d.b:ℝ)*(((↑(2*(2*u.d.m+2)):ℝ)+1)*Ratio.depth (2*(2*u.d.m+2))) +
        (↑(2*(2*u.d.m+2)):ℝ)*((u.d.b:ℝ)+1)) = _
  push_cast;rfl

theorem Wiring.eq_cost {D : Task F} (w : D.Wiring) :
    w.book.linearFee = (((D.h+1)*(2*D.m+2)+w.raw.arcs.length +
      (D.b*((2*(2*D.m+2)+1)*Ratio.depth (2*(2*D.m+2))) +
      2*(2*D.m+2)*(D.b+1)):ℕ):ℝ) := by
  have e : w.book.g.surface.arcs = w.raw.arcs := rfl
  rw [reply_eq,e];rfl

set_option maxHeartbeats 550000 in
theorem fee_eq : d.unitFee = (d.localCosts:ℝ) := by
  have c : d.fee =
      ((2*d.sizeOfRow+2+d.cap+d.Small.card*(2*d.a+2):ℕ):ℝ) := by
    rw [fee,topFee,d.stride_eq,d.son_count,sizeOfRow,d.length_eq]
    push_cast;ring
  have q : d.routing.cost = ((d.routing.both.length+2*d.sizeOfRow+2:ℕ):ℝ) := by
    rw [Router.cost]
    push_cast;rfl
  have t : d.book.linearFee =
      (((d.h+1)*(2*d.sizeOfRow+2)+d.routing.arcs.length +
      (d.b*((2*(2*d.sizeOfRow+2)+1)*d.logCost) + 2*(2*d.sizeOfRow+2)*(d.b+1)):ℕ):ℝ) := d.connection.eq_cost
  rw [unitFee,c,q,t,localCosts,sumCosts]
  push_cast;rfl

theorem log_le : d.logCost ≤ 50*HI.depth d.n d.r d.N := by
  have u : d.cap ≤ d.n := by
    simpa [cap,Static.capacity] using card_le_univ (localSupport univ d.H)
  have m : d.sizeOfRow ≤ 5*d.cap := d.connection.length_bound
  have g : 2*(2*(2*d.sizeOfRow+2)) ≤ 48*HI.span d.n d.r d.N := by
    unfold HI.span;omega
  have b := logFactor_scale g
  have p := logFactor_pos (HI.span d.n d.r d.N)
  unfold logCost Ratio.depth HI.depth
  omega

theorem local_le : d.unitFee ≤ (d.cost₀:ℝ) := by
  rw [d.fee_eq]
  apply Nat.cast_le.mpr
  have b : d.h ≤ d.a := (d.order.ready.grading.chart.birth _ d.cut).1.le
  have s : d.b ≤ 2*d.a+1 :=
    (Static.limit_clock d.c d.good d.bound d.hit d.cut).trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 b) 1)
  have x : d.routing.both.length ≤ 2*(25*Wiring.extent d+3*d.sizeOfRow) := by
    rw [Router.count]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right d.connection.volume _)
  exact sumCosts_bound d.connection.length_bound x (List.dedup_sublist _).length_le
    b s d.log_le (logFactor_pos _)

theorem paid_whole : Paid F job solved (fun d : Task F => (d.cost₀:ℝ)) :=
  paid.mono local_le

end Task

end

end

end

/-! No two parents can charge the same child. All support occurrences, child visits and crossing cells therefore have a joint global bound. -/
section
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
variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot
namespace Ordered
variable (h : Ordered s Z t a ds w)

include h in
theorem children_disjoint :
    (↑(cuts s Z t a) : Set (Static.Wall n r N)).PairwiseDisjoint (wallKids s Z t a) := by
  intro A m B b ne
  rw [Function.onFun,Finset.disjoint_left]
  intro K u v
  have p := (h.kid_iff ⟨A,m⟩).mp u
  have q := (h.kid_iff ⟨B,b⟩).mp v
  let L : ↥(sub₀) := ⟨K,p.1⟩
  have e := ((h.parent ⟨A,m⟩ L).mpr p).symm.trans ((h.parent ⟨B,b⟩ L).mpr q)
  exact ne (congrArg Subtype.val (h.index_inj e))

include h in
theorem child_sum :
    ∑ H ∈ cuts s Z t a, (wallKids s Z t a H).card ≤ (cuts s Z t a).card := by
  rw [← card_biUnion h.children_disjoint]
  apply card_le_card
  intro K m
  obtain ⟨C,g,v⟩ := mem_biUnion.mp m
  exact ((h.kid_iff ⟨C,g⟩).mp v).1

include h in
theorem label_sum :
    ∑ H ∈ cuts s Z t a, Static.capacity H ≤ n*a := by
  obtain ⟨_,h₀,_,_,_,_,g,hit⟩ := h.ready.grading.trace
  simpa only [card_univ,Fintype.card_fin,Static.capacity] using
    logged_volume h₀ g h.ready.grading.cap hit univ

include h in
theorem cross_sum :
    ∑ H ∈ cuts s Z t a, (wallCells s Z t a H).card ≤ r*n := by
  obtain ⟨_,h₀,_,_,_,_,_,_⟩ := h.ready.grading.trace
  have e := h₀.2
  exact (wallCells_bound s Z t a).trans (Nat.mul_le_mul (by omega) (by omega))

include h in
theorem size_eq : (cuts s Z t a).card = countAt w := by
  simpa only [Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr h.names).symm

include h in
theorem mass :
    ∑ H ∈ cuts s Z t a, measure a (Static.capacity H)
      (wallKids s Z t a H).card (wallCells s Z t a H).card ≤
    (a+1)*(n*a+countAt w)+(a+1)*countAt w+r*n := by
  simp only [measure,sum_add_distrib,← Finset.mul_sum,sum_const,nsmul_eq_mul,mul_one]
  rw [← h.size_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _
    (Nat.add_le_add_right h.label_sum _)) (Nat.mul_le_mul_left _ h.child_sum)) h.cross_sum

end Ordered
end

/-! Accounting for the actual numbers of rays reduces the former cubic condition to a square. -/
section
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join
open NR53.Shell (addr)
open UMP.Shell.Border

theorem square_sum {a n r m c : ℕ} (x : n ≤ m) (p : (a+1)^2 ≤ r)
    (q : c ≤ a*(5*m)) :
    (a+1)*(n*a+c)+(a+1)*c+r*n ≤ 12*(r*m) := by
  have y : n*a + c ≤ (a+1)*(6*m) := by
    have u := Nat.mul_le_mul_right a x
    nlinarith
  have z : (a+1)*(n*a+c) ≤ 6*(r*m) := by
    calc
      _ ≤ (a+1)*((a+1)*(6*m)) := Nat.mul_le_mul_left _ y
      _ = 6*((a+1)^2*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ p)
  have h : (a+1)*a ≤ r := le_trans (by nlinarith) p
  have g : (a+1)*c ≤ 5*(r*m) := by
    calc
      _ ≤ (a+1)*(a*(5*m)) := Nat.mul_le_mul_left _ q
      _ = 5*((a+1)*a*m) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
  have k := Nat.mul_le_mul_left r x
  omega

end

/-! Summation over the chronological array, including real and auxiliary labels. Depth is measured by the same logarithm as in the shortest augmenting search. -/
section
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
variable {H C D : Static.Wall n r N} {i j l : ℕ}
    {p q : Node n r N × Node n r N} {stock : Depot F}
local notation "δ₀" => UMP.Frozen.Chart.positivePart (Config.frozen (Reverse.setup s Z N) t a)
local notation "δ₁" => keptPairs s Z t a
local notation "sub₀" => cuts s Z t a
local notation "tr₀" => ds.map Step2.pivot

namespace Ordered
variable (h : Ordered s Z t a ds w)

def due (j : ℕ) :=
  if u : j < countAt w then workAt s Z t a (h.names ⟨j,u⟩).val else 1

theorem due_in (g : j < countAt w) :
    h.due j = workAt s Z t a (h.names ⟨j,g⟩).val := by rw [due,dite_eq_left g]

theorem due_pos (j : ℕ) : 1 ≤ h.due j := by
  have v : 0 < HI.depth n r N := logFactor_pos _
  rw [due]
  split
  · apply Nat.succ_le_of_lt
    unfold workAt tariff measure
    positivity
  · exact le_rfl

theorem due_sum : ∑ j ∈ range (countAt w), h.due j =
    ∑ H ∈ cuts s Z t a, workAt s Z t a H := by
  rw [Finset.sum_range,← Finset.sum_attach (cuts s Z t a)]
  exact Fintype.sum_equiv h.names _ (fun J : ↥(sub₀) => workAt s Z t a J.val)
    (fun i => h.due_in i.isLt)

theorem charges {m b : ℕ} (m₀ : n ≤ m) (p : 0 < b) (h₀ : (a+1)^2 ≤ b*r)
    (cap : countAt w ≤ a*(5*m)) :
    ∑ j ∈ range (countAt w), h.due j ≤ 36000*(b*((r+1)*(m+1)*HI.depth n r N)) := by
  rw [h.due_sum]
  simp only [workAt,tariff,← Finset.sum_mul,← Finset.mul_sum]
  have q := h.mass.trans ((Nat.add_le_add_left
    (Nat.mul_le_mul_right n (Nat.le_mul_of_pos_left r p)) _).trans (square_sum m₀ h₀ cap))
  have e : b*r*m ≤ b*((r+1)*(m+1)) := by
    rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3000
    (q.trans (Nat.mul_le_mul_left 12 e)))).trans_eq (by ring)

end Ordered

/-! Turn the local paid theorem into a single processor. Appropriateness of the earlier rows is proved internally at each step. -/
section

structure Evaluator (F : Type) [Field F] [DecidableEq F] where
  program : Code F (Job F) (Block F)
  C : ℕ
  ok : ∀ d : Task F, (program.run d.job).1 = d.solved ∧
    ((program.run d.job).2:ℝ) ≤ C*(d.cost₀:ℝ)

theorem compiled (F : Type) [Field F] [DecidableEq F] : Nonempty (Evaluator F) := by
  obtain ⟨p,c,h⟩ := Task.paid_whole (F:=F)
  exact ⟨p,c,h⟩

namespace Evaluator
variable (q : Evaluator F)
def run (x : Job F) := (q.program.run x).1
def argument (h : Ordered s Z t a ds w) (J : ↥(sub₀)) (l : Library F) : Job F :=
  (((w,manual w),h.index J),l)

theorem applied (h : Ordered s Z t a ds w) (J : ↥(sub₀)) (l : Library F)
    (z : h.Children J l) :
    StoresBlock s Z t a (tr₀) J.val (q.run (argument h J l)) ∧
    ((q.program.run (argument h J l)).2:ℝ) ≤ q.C * (workAt s Z t a J.val:ℝ) := by
  obtain ⟨p,v,u⟩ := h.prior_rows J l z
  obtain ⟨A,basis,T,k,x,y,good,hit⟩ := h.ready.grading.trace
  let d : Task F := ⟨n,r,N,a,s,Z,t,ds,w,h,J,l,p,v,u,
    Static.Records.table s Z t a J.val p,fun _ m => m,fun _ m => m,
    A,basis,T,good,k,x,y,hit⟩
  have r₀ := q.ok d
  refine ⟨?_,r₀.2⟩
  change StoresBlock s Z t a (tr₀) J.val (q.program.run d.job).1
  rw [r₀.1]
  exact d.stored

def processor : Processor F Manual where
  plan := manual
  compute := q.run
  spec h J l z := (q.applied h J l z).1

theorem per_index (h : Ordered s Z t a ds w) (i : Fin (countAt w)) :
    ((q.program.run (q.processor.used w i.val)).2:ℝ) ≤
      q.C*(workAt s Z t a (h.names i).val:ℝ) := by
  let J := h.names i
  have v := q.processor.written h (h.bound J).le
  have u := (q.applied h J _ (h.children J v)).2
  rw [show argument h J (q.processor.memory w (h.index J)) =
    q.processor.used w i.val by unfold argument J;rw [h.at_eq];rfl] at u
  exact u

end Evaluator

end

end

/-! Specialize the visit analysis to the actual input and logarithmic history. All recursive calls read only the prefix already computed. -/
section
open Ordinary.HI.Capture
variable {F X : Type} [Field F] [DecidableEq F] {i j k l : ℕ} {ι : Type*}
open UMP.Shell.Chain UMP.Shell.Chain.Probe
open Static Static.Records Static.Records.Plan Static.Join
open NR53.Shell (addr)
open UMP.Shell.Border
open Ordinary.Route Processor
namespace Evaluator
variable (q : Evaluator F) (c : HI.Simulation F) (δ : ℝ)

def boundedAt (i : Tower F) (u : ℕ → ℝ) :=
  (∀ j < length c i, 1 ≤ u j) ∧
  (∑ j ∈ range (length c i), u j ≤ (36000:ℝ)*Bands.charge δ i) ∧
  ∀ j < length c i, ((q.program.run (q.processor.used (snapshot c i) j)).2:ℝ) ≤ q.C*u j

theorem charged_at (i : Tower F) : ∃ u, q.boundedAt c δ i u := by
  let z := i.val.1
  have d := i.property
  obtain ⟨t,ds,x,y,e⟩ := hit d
  obtain ⟨h⟩ := chronological c d e
  have v : HI.Capture.extent z ≤ 5*spanSize z.1 := by
    have p := d.pos
    change 0 < z.1.rows at p
    unfold HI.Capture.extent HI.reserve HI.span spanSize;omega
  have b := h.charges (show z.1.pairs ≤ spanSize z.1 by unfold spanSize;omega)
    i.room.pos (d.square.trans (Nat.le_mul_of_pos_left _ i.room.pos)) ((snapshot_length c i).trans (Nat.mul_le_mul_left _ v))
  refine ⟨fun j => (h.due j:ℝ),fun j _ => by dsimp only;exact_mod_cast h.due_pos j,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left (extra_budget δ i) (by norm_num))
    change ∑ j ∈ range (length c i), (h.due j:ℝ) ≤ 36000*((i.width:ℝ)*(HI.prepTime z.1:ℝ))
    exact_mod_cast b
  · intro j m
    dsimp only
    rw [h.due_in m]
    exact q.per_index h ⟨j,m⟩

theorem bounded : ∃ u, q.processor.Bounded c δ u 36000 := by
  choose u h using q.charged_at c δ
  refine ⟨u,paid_manual c δ,fun i => (h i).1,?_,?_⟩
  · intro i
    rw [Nat.cast_ofNat]
    exact (h i).2.1
  · exact ⟨q.program,q.C,fun j => ⟨rfl,(h j.1).2.2 _ j.2.isLt⟩⟩

theorem compiled_menu (hδ : 0 < δ) :
    MenuCost (2+δ) (oneRate (2+δ)) (HI.first F)
      (q.processor.cache c).collect.generator.builder.higher.install := by
  obtain ⟨_,h⟩ := q.bounded c δ
  exact h.menu hδ

end Evaluator
end

end NR53.Ladder.Wall
