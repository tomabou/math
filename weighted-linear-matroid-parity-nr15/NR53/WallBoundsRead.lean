import NR53.WallRowOrder
import NR53.WallSlotFixed
import NR53.ReelFlat
import NR53.WallSockets

/-! Read the support directory once to extract the direct records and directory entries of each child. -/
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

def topFee : ℝ := ((stride d.w+1:ℕ):ℝ)
def fee : ℝ := ((2*d.tokenList.length+2:ℕ):ℝ) + (d.cap:ℝ) + d.sons.length*d.topFee
theorem charge_sons : (d.sons.length:ℝ)*d.topFee ≤ d.fee :=
  le_add_of_nonneg_left (by positivity)
theorem charge_cap : (d.cap:ℝ) ≤ d.fee :=
  (le_add_of_nonneg_left (by positivity)).trans (le_add_of_nonneg_right (by unfold topFee;positivity))
theorem fee_min : (↑(2*d.tokenList.length+2):ℝ) ≤ d.fee :=
  (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by unfold topFee;positivity))
theorem top_min : Budget (topFee (F := F)) := fun d => by unfold topFee;push_cast; simp
theorem funded : Budget (fee (F := F)) := fun d =>
  le_trans (by exact_mod_cast (show 1 ≤ 2*d.tokenList.length+2 by omega)) d.fee_min
theorem charge_rows : (d.tokenList.length:ℝ) ≤ d.fee :=
  (Nat.cast_le.mpr (by omega : d.tokenList.length ≤ 2*d.tokenList.length+2)).trans d.fee_min
theorem charge_local : (d.localIds.length:ℝ) ≤ d.fee := by rw [ids_count];exact d.charge_cap
theorem charge_atoms : (d.atoms.length:ℝ) ≤ d.fee :=
  (Nat.cast_le.mpr (List.length_filter_le _ _)).trans d.charge_local
theorem charge_kids : (d.sons.length:ℝ) ≤ d.fee :=
  (le_mul_of_one_le_right (by positivity) (top_min _)).trans d.charge_sons

theorem paid_local : Paid F L₀ (fun d => Reel.image 0 Fin.val d.localIds) fee := by
  let a := fun d : Task F => (arrangeAll d.w).2.2 d.idx
  let z := Fixed.var (F := F) (X := Job F)
  have l : Paid F L₀ a fee := (z.fst.fst.snd.fst.snd.snd.get z.fst.snd).paid _ funded
  have u := l.seq (Names.paid (a := a) (e := fun d => Ordered.pairId d.J)
    (fun d => d.labels) funded (fun d => by rw [show (a d).1 = d.cap from d.order.capacity d.J]
                                            exact d.charge_cap))
  let x := Fixed.var (F := F) (X := Job F × ℕ)
  refine Reel.map (a := L₀) (D := Pos) (C := fun d => Fin d.n) (l := fun d => d.labels.seq)
    (d := fun _ => 0) (f := fun d => Ordered.pairId d.J) (e' := fun _ => Fin.val)
    (m := fun _ i => i.val) funded ?_ u (.num 0)
    (x.snd.rem (fixed_numberReal x.fst.fst.fst.fst)) ?_
  · intro d;rw [Names.length,d.order.capacity];exact d.charge_cap
  · intro d i _
    change i.val.val = Ordered.pairId d.J i % numberReal d.w
    simp [Ordered.pairId,d.order.number_real,Nat.mod_eq_of_lt i.val.isLt]

theorem paid_atoms : Paid F L₀ (fun d => Reel.image 0 Fin.val d.atoms) fee := by
  let x := Fixed.var (F := F) (X := Job F × ℕ)
  exact Reel.filter (a := L₀) (l := localIds) (f := fun _ => Fin.val) (m := own)
    funded charge_local paid_local (.num 0)
    ((x.fst.fst.fst.snd.snd.get ((Fixed.num 2).times x.snd)).eq x.fst.fst.snd)
    (fun _ _ _ => rfl)

/-! Once record handles are available, materialize the two port arrays, flags and tickets using linear tabulations. -/
abbrev lines := (d.job,d.sheets)
abbrev Material (F : Type) := Job F × Reel.Data (Descriptor F)

theorem fixed_panel {u : X → Atlas F} {x j : X → ℕ} {v : X → Reel.Data (Descriptor F)}
    (w : Fixed F u) (k : Fixed F j) (z : Fixed F v) (i : Fixed F x) :
    Fixed F (fun t => panel (u t) (j t) (v t) (x t)) := by
  let r := (Fixed.num 2).times z.fst
  exact (i.lt z.fst).by_test (fixed_read z i).snd.snd.fst ((i.lt r).by_test
    (fixed_read z (i.dec z.fst)).snd.snd.snd ((i.eq r).by_test
      ((fixed_atNode w (fixed_tipIndex w k)).pair (fixed_rootLevel w k))
      (fixed_missing.pair (.num 0))))

theorem paid_arrays : Paid F (lines (F:=F)) (fun d => (d.tickets.items,
    d.connection.bits,d.vectors,d.levels)) fee := by
  let z := Fixed.var (F := F) (X := Material F)
  let x := Fixed.var (F := F) (X := Material F × ℕ)
  let y := fixed_read x.fst.snd x.snd
  let n := ((Fixed.num 2).times z.snd.fst).inc (.num 2)
  let p := fixed_panel x.fst.fst.fst.fst.fst x.fst.fst.fst.snd x.fst.snd x.snd
  have a := z.snd.fst.payTab fixed_nullDesc.fst y.fst (lines (F:=F)) funded charge_rows
  have b := z.snd.fst.payTab ((Fixed.bit false).pair (.bit false)) y.snd.fst
    (lines (F:=F)) funded charge_rows
  have l := n.payTab fixed_missing p.fst (lines (F:=F)) funded fee_min
  have v := n.payTab (.num 0) p.snd (lines (F:=F)) funded fee_min
  exact a.pair (b.pair (l.pair v))

/-! Locate the highest occupied stage exactly once per child. Each search scans the common stage horizon. -/
abbrev Son (F : Type) [Field F] [DecidableEq F] := Member (sons (F := F))
def stamp := (d.child K,d.maxStage K)
def sonArg (j : Son F) := (j.1.job,j.1.child j.2.val)
def stampArg (j : Son F) := (j.1.job,j.1.stamp j.2.val)

theorem paid_sons : Paid F L₀ (fun d => Reel.image 0 d.child d.sons) fee := by
  let a := fun d : Task F => (arrangeAll d.w).1 d.idx
  let z := Fixed.var (F := F) (X := Job F)
  have l : Paid F L₀ a fee := (z.fst.fst.snd.fst.fst.get z.fst.snd).paid _ funded
  exact l.seq (Names.paid (a := a) (e := child)
    (fun d => d.kids) funded (fun d => by
      have q := d.charge_kids
      rw [sons,Names.length] at q
      exact q))

theorem paid_stamp : Paid F (sonArg (F:=F)) (fun j => j.1.stamp j.2.val) (fun j => j.1.topFee) := by
  let z := Fixed.var (F := F) (X := Job F × ℕ)
  let v := Fixed.var (F := F) (X := (Job F × ℕ) × ℕ)
  let a := fixed_socket v.fst.fst.fst.fst.fst v.fst.snd
  let test := (v.snd.eq (.num 0)).either
    ((Fixed.num 0).lt (((v.fst.fst.snd.fst.get a).get v.snd).fst))
  have p : Paid F (sonArg (F:=F)) (fun j => maxRead j.1.w j.1.lib (j.1.child j.2.val))
      (fun j => j.1.topFee) :=
    ((fixed_stride z.fst.fst.fst.fst).inc (.num 1)).argmax test v.snd.asInt _
      (fun i => top_min i.1) (fun _ => le_rfl)
  exact Paid.input.snd.pair (p.congr fun j => j.1.maximum j.2.val)

theorem paid_stamps :
    Paid F L₀ (fun d => Reel.image (0,0) d.stamp d.sons) fee := by
  have v := Reel.mapOn (D := Kid) (C := Kid) (a := L₀) (l := sons)
    (f := child) (m := fun _ => id) (d := fun _ => 0)
    (e' := stamp) funded top_min 1 (fun d => by
      rw [Nat.cast_one,one_mul];exact d.charge_sons)
    paid_sons ((Fixed.num 0).pair (.num 0)) paid_stamp
  exact v.congr fun _ => by rw [List.map_id]

theorem paid_left :
    Paid F L₀ (fun d => Reel.image nullMark d.mark (d.atoms.map Sum.inl)) fee := by
  let z := Fixed.var (F := F) (X := Job F × ℕ)
  exact Reel.map (a := L₀) (l := atoms) (d := fun _ => 0) (C := Token)
    (f := fun _ => Fin.val) (e' := mark) (m := fun _ => Sum.inl) funded charge_atoms
    paid_atoms fixed_nullMark
    ((Fixed.bit false).pair (z.snd.pair ((Fixed.num 1).pair (.num 0)))) (fun _ _ _ => rfl)

/-! The stage list has at most one position for each emitted record, since gaps are explicitly present. Storage for a stage is proportional to its output. -/
section
local notation "I₀" => Son F
local notation "A₀" => Job F × ℕ × ℕ

def allStages (j : I₀) := j.1.stages j.2.val
def stage (j : I₀) (k : ℕ) := j.1.stageNames j.2.val k
abbrev Sub (F : Type) [Field F] [DecidableEq F] := Member (allStages (F:=F))
def argAt (j : Sub F) := (stampArg j.1,j.2.val)
def many (j : Sub F) := max 1 (j.1.1.sitesAt j.1.2.val j.2.val).length

theorem through (l : List ℕ) : l.length ≤ (l.flatMap (d.stageNames K)).length := by
  induction l with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append,stageNames,
      List.length_map,List.length_range]
    omega

theorem count_stages (j : I₀) : j.1.maxStage j.2.val ≤ (j.1.family j.2.val).length := by
  have h := j.1.through j.2.val (allStages j)
  rw [allStages,stages,List.length_range'] at h
  exact h

theorem charge_many (j : Sub F) :
    (many j:ℝ) ≤ Reel.segment (l := allStages (F:=F)) stage j := by
  unfold Reel.segment stage stageNames
  rw [List.length_map,List.length_range]
  exact le_add_of_nonneg_right zero_le_one

theorem stage_ok {r k : ℕ} (h : k ∈ List.range' 1 r) : 0 < k ∧ k ≤ r := by
  obtain ⟨u,b,rfl⟩ := List.mem_range'.mp h
  omega

theorem paid_many : Paid F (argAt (F:=F)) many (Reel.segment (l := allStages (F:=F)) stage) := by
  let z := Fixed.var (F := F) (X := A₀ × ℕ)
  let a := fixed_socket z.fst.fst.fst.fst.fst z.fst.snd.fst
  let n := ((z.fst.fst.snd.fst.get a).get z.snd).fst
  apply ((fixed_max (.num 1) n).paid _ (fun _ => by unfold Reel.segment;simp)).congr
  intro j
  have m : j.2.val ∈ List.range' 1 (j.1.1.maxStage j.1.2.val) := j.2.property
  have ⟨p,q⟩ := stage_ok m
  exact congrArg (max 1) (j.1.1.count_eq j.1.2.val p q)

theorem paid_stage : Paid F (argAt (F:=F))
    (fun j => Reel.image nullMark j.1.1.mark (stage j.1 j.2.val)) (Reel.segment (l := allStages (F:=F)) stage) := by
  let z := Fixed.var (F := F) (X := (A₀ × ℕ) × ℕ)
  have h : Budget (Reel.segment (l := allStages (F:=F)) stage) := fun _ => by unfold Reel.segment;simp
  have q := paid_many.seq (paid_range h charge_many)
  refine Reel.map (a := argAt (F:=F)) (D := fun _ => ℕ)
    (C := fun j => j.1.1.Token) (l := fun j => List.range (many j)) (d := fun _ => 0)
    (f := fun _ => id) (e' := fun j => j.1.1.mark)
    (m := fun j i => Sum.inr (j.1.2.val,j.2.val,i)) h
    (fun j => by rw [List.length_range];exact charge_many j) q fixed_nullMark
    ((Fixed.bit true).pair (z.fst.fst.snd.fst.pair (z.fst.snd.pair z.snd))) ?_
  exact fun _ _ _ => rfl

/-! Concatenate the stages of each child, then the children. Scalar record decoding and materialization are charged on the emitted list. -/
abbrev childFee := Reel.segment (l := sons (F:=F)) family
theorem stage_min : Budget (childFee (F:=F)) := fun _ => by unfold childFee Reel.segment;simp
theorem covers_height (j : I₀) :
    (j.1.maxStage j.2.val:ℝ) ≤ childFee j :=
  (Nat.cast_le.mpr (count_stages j)).trans (le_add_of_nonneg_right zero_le_one)

theorem paid_stages : Paid F (stampArg (F:=F)) (fun j => Reel.image 0 id (allStages j))
    childFee := by
  let z := Fixed.var (F:=F) (X := A₀ × ℕ)
  let n := fun j : I₀ => j.1.maxStage j.2.val
  have v : Paid F (stampArg (F:=F)) (fun j => Reel.image 0 id (List.range (n j))) childFee :=
    Paid.input.snd.snd.seq (paid_range (n := n) stage_min covers_height)
  have q := Reel.map (a := stampArg (F:=F)) (D := fun _ => ℕ) (C := fun _ => ℕ)
    (l := fun j => List.range (n j)) (d := fun _ => 0) (f := fun _ => id)
    (e' := fun _ => id) (m := fun _ i => 1+i) stage_min
    (fun j => by rw [List.length_range];exact covers_height j)
    v (.num 0) ((Fixed.num 1).inc z.snd) (fun _ _ _ => rfl)
  exact q.congr fun j => by rw [allStages,stages,List.range'_eq_map_range]

theorem paid_family : Paid F (stampArg (F:=F))
    (fun j => Reel.image nullMark j.1.mark (j.1.family j.2.val)) childFee := by
  refine Reel.flat (a := stampArg (F:=F)) (l := allStages) (m := stage)
    (d := fun _ => 0) (f := fun _ => id) (e' := fun j => j.1.mark)
    stage_min 2 ?_ paid_stages fixed_nullMark paid_stage
  intro j
  have h : ((allStages j).length:ℝ) ≤ childFee j := by
    rw [allStages,stages,List.length_range'];exact covers_height j
  have g : (((allStages j).flatMap (stage j)).length:ℝ) ≤ childFee j :=
    le_add_of_nonneg_right zero_le_one
  rw [Nat.cast_ofNat]
  linarith

theorem paid_right : Paid F L₀ (fun d =>
    Reel.image nullMark d.mark (d.sons.flatMap d.family)) fee := by
  refine Reel.flat (a := L₀) (l := sons) (m := family) (d := fun _ => (0,0))
    (f := stamp) (e' := mark) funded 2 ?_ paid_stamps fixed_nullMark paid_family
  intro d
  have g := d.charge_rows
  rw [tokenList,List.length_append,Nat.cast_add] at g
  rw [Nat.cast_ofNat]
  linarith [d.charge_kids, Nat.cast_nonneg (α:=ℝ) (d.atoms.map (Sum.inl (β:=d.Kid × ℕ × ℕ))).length]

theorem paid_marks : Paid F L₀ marks fee := by
  apply ((paid_left.pair paid_right).seq (paid_concat _ _ funded ?_)).congr
  · exact fun _ => concat_eq
  · intro d;rw [Reel.length,List.length_map];exact d.charge_atoms

theorem paid_sheets : Paid F L₀ sheets fee := by
  let z := Fixed.var (F:=F) (X := Job F × Mark)
  have p := Reel.map (a := L₀) (D := Token) (C := Token)
    (l := tokenList) (f := mark) (d := fun _ => nullMark)
    (e' := fun d i => descriptor d.job (d.mark i)) (m := fun _ => id) funded charge_rows
    paid_marks fixed_nullDesc (fixed_descriptor z.fst z.snd) (fun _ _ _ => rfl)
  exact p.congr fun _ => by rw [List.map_id,sheets]

end

/-! Compute both side capacities by counting labels in the local directory. The count is insensitive to the order of storage. -/
def indicator (b x : Bool) := if x = b then 1 else (0:ℕ)
abbrev realTable (v : Job F) := v.1.1.2.1.2.2 v.1.2
def ticketSide (w : Atlas F) (x : ℕ) := HI.baseAt (lastPanel w.1).1 x
def countOn (v : Job F) (b : Bool) := totalN (realTable v).1 fun i =>
  indicator b (ticketSide v.1.1.1 (2*((realTable v).2 i % numberReal v.1.1.1)))
def side (v : Job F) (b : Bool) :=
  2*countOn v b + indicator b (ticketSide v.1.1.1 (tipIndex v.1.1.1 v.1.2))

theorem indicator_count (b : Bool) (i : Fin d.n) :
    indicator b (ticketSide d.w (2*i.val)) = if i ∈ sideSet d.s b then 1 else 0 := by
  let x : Node d.n d.r d.N := .inl (i,false)
  have e : ticketSide d.w (2*i.val) = decide (i ∈ d.s) :=
    d.order.ready.grading.view.book.side x
  rw [e,indicator]
  cases b <;> simp [sideSet]

theorem countOn_eq (b : Bool) :
    countOn d.job b = (localSupport (sideSet d.s b) d.H).card := by
  let f := fun i : Fin d.n => if i ∈ sideSet d.s b then 1 else (0:ℕ)
  have eq : d.Local₀.filter (· ∈ sideSet d.s b) = localSupport (sideSet d.s b) d.H := by
    ext x
    simp [Local₀,localSupport,and_comm]
  rw [← eq]
  have u := Finset.sum_boole (R:=ℕ) (· ∈ sideSet d.s b) d.Local₀
  rw [Nat.cast_id] at u
  rw [← u]
  change _ = ∑ x ∈ d.Local₀, f x
  rw [← Finset.sum_attach]
  unfold countOn totalN
  apply Fintype.sum_equiv d.labels.choose _ (fun x : d.Pos => f x.val)
  intro i
  let z := d.labels.choose i
  have g : (realTable d.job).2 i.val = z.val.val + d.h*d.n :=
    (d.labels.choose_spec i).symm
  change indicator b (ticketSide d.w (2*((realTable d.job).2 i.val % numberReal d.w))) = f z.val
  rw [g,d.order.number_real,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt z.val.isLt]
  exact d.indicator_count b z.val

theorem side_eq (b : Bool) : side d.job b = Static.sideCap d.s d.Z d.t d.a d.H b := by
  have q : ticketSide d.w d.topId = (Reverse.setup d.s d.Z d.N).base (λ₀) := by
    rw [show d.topId = HI.ident (λ₀) from d.tip_at d.J]
    exact d.order.ready.grading.view.book.side _
  rw [side,d.countOn_eq,Static.sideCap]
  change 2*_ + indicator b (ticketSide d.w d.topId) = _
  rw [q,indicator]
  by_cases h : (Reverse.setup d.s d.Z d.N).base (λ₀) = b <;> simp [h]

/-! Read the certified stopping limit using the child clock, tip price and the two side counts. All counts are sums of scalar indicators. -/
def timeRoom (v : Job F) :=
  let w := v.1.1.1
  let j := v.1.2
  ((↑(2*clock w.1 j+1) : ℤ) - 2*w.2.2 (tipIndex w j)).toNat

def cutoff (v : Job F) :=
  min (realTable v).1 (min (timeRoom v) (min (side v true) (side v false)))

theorem cap_at : (realTable d.job).1 = d.cap := d.order.capacity d.J
theorem timeRoom_eq : timeRoom d.job =
    ((ζ).positivePart.nodeTime d.H - 2*(ζ).positivePart.level (λ₀)).toNat := by
  change ((↑(2*clock d.w.1 (d.order.index d.J)+1):ℤ) - 2*d.w.2.2 d.topId).toNat = _
  rw [logged_nodeTime d.basis d.good d.bound d.hit d.cut,
    ← (d.order.where_at d.J).1,show d.topId = HI.ident (λ₀) from d.tip_at d.J,
    d.order.ready.value _ (.tip _ (split_read d.c d.cut).1)]
  push_cast
  rfl

theorem cutoff_eq : cutoff d.job = d.b := by
  rw [cutoff,d.cap_at,d.timeRoom_eq,d.side_eq,d.side_eq];rfl

theorem fixed_indicator {x : X → Bool} (h : Fixed F x) (b : Bool) :
    Fixed F (fun i => indicator b (x i)) := by
  cases b
  · exact h.neg.ofBool.congr (fun i => by cases u : x i <;> simp [indicator])
  · exact h.ofBool

theorem fixed_realTable {x : X → Job F} (h : Fixed F x) :
    Fixed F (fun i => realTable (x i)) :=
  h.fst.fst.snd.fst.snd.snd.get h.fst.snd

theorem fixed_ticketSide {w : X → Atlas F} {i₀ : X → ℕ} (h : Fixed F w) (q : Fixed F i₀) :
    Fixed F (fun i => ticketSide (w i) (i₀ i)) :=
  HI.fixed_baseAt (fixed_last h.fst).fst q

theorem paid_countOn (b : Bool) : Paid F L₀ (fun d => countOn d.job b) fee := by
  let x := Fixed.var (F:=F) (X:=Job F × ℕ)
  let w := x.fst.fst.fst.fst
  let k := ((fixed_realTable x.fst).snd.get x.snd).rem (fixed_numberReal w)
  exact (fixed_realTable Fixed.var).fst.sumN (fixed_indicator
    (fixed_ticketSide w ((Fixed.num 2).times k)) b) _ funded
    (fun d => by rw [d.cap_at];exact d.charge_cap)

theorem paid_side (b : Bool) : Paid F L₀ (fun d => side d.job b) fee := by
  let x := Fixed.var (F:=F) (X:=Job F × ℕ)
  let w := x.fst.fst.fst.fst
  let p := fixed_indicator (fixed_ticketSide w (fixed_tipIndex w x.fst.fst.snd)) b
  exact (Paid.input.pair (paid_countOn b)).thenFixed
    (((Fixed.num 2).times x.snd).inc p) funded

theorem paid_limit : Paid F L₀ Task.b fee := by
  let x := Fixed.var (F:=F) (X:=Job F × ℕ × ℕ)
  let w := x.fst.fst.fst.fst
  let j := x.fst.fst.snd
  let t := (((Fixed.num 2).times (fixed_clock w j)).inc (.num 1)).asInt
  let p := w.snd.snd.get (fixed_tipIndex w j)
  let u := (t.minus ((Fixed.num 2).scale p)).clip
  have a := Paid.input.pair ((paid_side (F:=F) true).pair (paid_side false))
  have v : Paid F L₀ (fun d => cutoff d.job) fee :=
    a.thenFixed (fixed_min (fixed_realTable x.fst).fst
      (fixed_min u (fixed_min x.snd.fst x.snd.snd))) funded
  exact v.congr cutoff_eq

end Task

end NR53.Ladder.Wall
