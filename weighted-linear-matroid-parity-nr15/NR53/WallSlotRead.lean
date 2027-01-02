import NR53.WallRouterArcs
import NR53.NameSequence

/-! Assemble the scalar data for a local request. A single read and write of an accumulated row handles each distinct contact. -/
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
open NR53.Shell (addr)
open UMP.Shell.Border
namespace Router
variable (a : Router F) {i j : ℕ}
open NR53.Apart
local notation "ι₀" => @id (Router F)

def out : ReplyBook.Raw F :=
  ((((a.m,a.1.2.1,a.1.2.2.1),(a.2.2.2.2.2,a.names),a.grid,edges a.arcs),a.1.2.2.2),
    a.2.2.2.2.1,a.2.2.1)

theorem paid_names : Paid F ι₀ names cost :=
  (((Fixed.num 2).times Fixed.var.fst.fst.fst).inc (.num 2)).payTab (.num 0)
    (fixed_number Fixed.var.fst Fixed.var.snd) _ budget room

theorem paid_reps : Paid F ι₀ reps cost := by
  let z := Fixed.var (F := F) (X := Router F × ℕ)
  have s : Paid F ι₀ (fun a => Apart.ids (List.range (2*a.m+2))) cost :=
    ((((Fixed.num 2).times Fixed.var.fst.fst.fst).inc (.num 2)).paid _ budget).seq
      (Reel.paid_range (n := fun a => 2*a.m+2) budget room)
  exact Reel.paid_scatter (l := fun a : Router F => List.range (2*a.m+2))
    (d := fun _ => 0) (f := fun _ => id) (b := numberAt) (g := fun _ => id)
    budget (by simpa only [List.length_range] using room (F:=F)) s (.num 0)
    (fixed_number z.fst z.snd) z.snd (fun _ _ _ => rfl) (fun _ _ _ => rfl)

theorem paid_grid : Paid F ι₀ grid cost := by
  let r := fun a : Router F => (a,a.reps)
  apply (Paid.input.pair paid_reps).seq
  apply Reel.linear (l := arcs) (a := r) (d := fun _ => (0,0)) (f := fun _ => id)
    (r := place) budget small (Paid.input.fst.seq paid_arcs)
    (((Fixed.lit 0).empty.empty).paid _ budget)
  let z := Fixed.var (F := F) (X := (Router F × Mem ℕ) × Arc × Grid F)
  let x := z.snd.fst.fst
  let y := z.snd.fst.snd
  let p := fixed_signal z.fst.fst (z.fst.snd.get x) (z.fst.snd.get y)
  exact (z.snd.snd.put x ((z.snd.snd.get x).put y p)).paid _ (fun _ => le_rfl)

theorem paid : Paid F ι₀ out cost := by
  have p := Paid.input (F := F) (a := ι₀) (T := cost)
  have r := p.snd.snd.snd.snd
  have c := p.fst.fst.fst.pair (p.fst.snd.fst.pair p.fst.snd.snd.fst)
  exact ((c.pair ((r.snd.pair paid_names).pair
    (paid_grid.pair paid_arcs))).pair p.fst.snd.snd.snd).pair (r.fst.pair p.snd.snd.fst)

end Router
end

/-! Include the immediate owner map so direct support membership is a single table lookup. -/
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

theorem paid_directMap (v : ι → Atlas F) (h : Budget U) (d : ∀ i, DirBudget (v i) (U i)) :
    Paid F v (fun i => directMap (v i)) U := by
  let B := Atlas F × Mem ℕ
  have b (i) : (countAt (v i):ℝ) ≤ U i :=
    (le_mul_of_one_le_right (by positivity) (by simp)).trans (d i).walls
  let x := Fixed.var (F := F) (X := B)
  let y := Fixed.var (F := F) (X := B × ℕ)
  let z := Fixed.var (F := F) (X := (B × ℕ) × ℕ)
  have g := z.fst.fst.fst
  have j := z.fst.snd
  have u := Paid.input.pair (paid_addresses v h b)
  exact u.seq (x.fst.fst.fst.snd.minTable x.fst.fst.fst.fst (fixed_countAt y.fst.fst)
      (fixed_trialOwner g z.fst.fst.snd (.num 0) j z.snd) _ h (fun i => (d i).sites))

abbrev Manual := Directory × Mem ℕ
def manual (w : Atlas F) : Manual := (arrangeAll w,directMap w)
abbrev Job (F : Type) := Query F Manual

namespace Processor
open Ordinary.Route
theorem paid_direct (c : HI.Simulation F) (δ : ℝ) :
    Paid F (snapshot c) (fun i => directMap (snapshot c i)) (Bands.charge δ) := by
  let U := fun i : Tower F => 5*amount i.val.1
  have b : Budget U := by
    intro i
    have p := i.property.pos
    unfold U amount
    exact_mod_cast (show 1 ≤ 5*(i.val.1.1.rows*spanSize i.val.1.1) by
      have : 0 < spanSize i.val.1.1 := by unfold spanSize;omega
      exact Nat.succ_le_of_lt (by positivity))
  apply (paid_directMap (snapshot c) b (directory c)).grow 5
  intro i
  simpa only [U,Nat.cast_ofNat] using mul_le_mul_of_nonneg_left
    ((load_le i.val.1).trans (load_budget δ i)) (by norm_num : (0:ℝ) ≤ 5)

theorem paid_manual (c : HI.Simulation F) (δ : ℝ) :
    Paid F (snapshot c) (fun i => manual (snapshot c i)) (Bands.charge δ) :=
  (paid_directory c δ).pair (paid_direct c δ)

end Processor

end

/-! The directory gives all children and all local pair names. A comparison with the lowest containing wall isolates exactly the direct pairs. -/
section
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

abbrev Local₀ := localSupport univ d.H
abbrev Small := wallKids d.s d.Z d.t d.a d.H
abbrev Kid := ↥d.Small
abbrev Pos := ↥d.Local₀
abbrev idx := d.order.index d.J
abbrev job : Job F := (((d.w,manual d.w),d.idx),d.lib)
abbrev kids := d.order.children_ids d.J
abbrev labels := d.order.real_ids d.J

def sons := d.kids.seq
def localIds := d.labels.seq.map (fun i => i.val)
def own (i : Fin d.n) := decide (directMap d.w (2*i.val) = d.idx)
def atoms := d.localIds.filter d.own

theorem son_count : d.sons.length = d.Small.card := by
  rw [sons,Names.length,d.kids.count,Fintype.card_coe]

theorem ids_count : d.localIds.length = d.cap := by
  rw [localIds,List.length_map,Names.length,d.order.capacity]

theorem is_direct (i : Fin d.n) : d.own i = true ↔ i ∈ directIds d.s d.Z d.t d.a d.H := by
  let x : Node d.n d.r d.N := .inl (i,false)
  have e : 2*i.val = HI.ident x := rfl
  rw [own,e,decide_eq_true_eq,directMap,tab_in _ _
    ((HI.size_id _).trans_eq d.order.ready.grading.chart.width.symm),idx,d.order.direct,
    directIds,directPart_iff,d.order.on_pair]
  refine and_congr_right (fun _ => ⟨?_,?_⟩)
  · intro u K m
    exact u _ ((d.order.kid_iff d.J).mp K.property)
      ((d.order.on_pair ⟨K.val,(kid_data K).1⟩ i).mp m)
  · intro u K m p
    exact u ⟨K,(d.order.kid_iff d.J).mpr m⟩ ((d.order.on_pair ⟨K,m.1⟩ i).mpr p)

theorem has_local (i : Fin d.n) : i ∈ d.localIds ↔ i ∈ d.Local₀ := by
  rw [localIds,List.mem_map]
  refine ⟨?_,fun h => ⟨⟨i,h⟩,d.labels.all _,rfl⟩⟩
  rintro ⟨k,_,rfl⟩
  exact k.property

theorem has_atom (i : Fin d.n) : i ∈ d.atoms ↔ i ∈ directIds d.s d.Z d.t d.a d.H := by
  rw [atoms,List.mem_filter,d.is_direct,d.has_local]
  exact and_iff_right_of_imp (fun h => (directPart_iff.mp h).1)

theorem atoms_distinct : d.atoms.Nodup :=
  (d.labels.distinct.map (fun _ _ => Subtype.ext)).filter _

end Task
end

/-! The previously stored blocks supply the child cache for a single visit. There is no assumption that unprocessed slots contain valid rows. -/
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

theorem prior_rows (J : ↥(sub₀)) (l : Library F) (z : h.Children J l) :
    ∃ p : Static.Cache n r N F, Static.ChildrenOK s Z t a (tr₀) J.val p ∧
      ∀ K : ↥(sub₀), ExternalBuds.Child (δ₀) J.val K.val →
        let v := fetch l (h.key K)
        DisplaysRow s Z t a K.val (p K.val) v.1 ∧ Indexed n a v := by
  classical
  have obtainRow (K : ↥(sub₀)) : ∃ b : Row n r N F, ExternalBuds.Child (δ₀) J.val K.val →
      Static.CorrectAt s Z t a (tr₀) K.val b ∧
        DisplaysRow s Z t a K.val b (fetch l (h.key K)).1 := by
    by_cases e : ExternalBuds.Child (δ₀) J.val K.val
    · obtain ⟨b,u,v⟩ := (z K e).1
      exact ⟨b,fun _ => ⟨u,v⟩⟩
    · exact ⟨fun _ => Static.blank,fun p => (e p).elim⟩
  choose b ok using obtainRow
  let p := fun C : Static.Wall n r N =>
    if m : C ∈ cuts s Z t a then b ⟨C,m⟩ else fun _ => Static.blank
  have eq (K : ↥(sub₀)) : p K.val = b K := dite_eq_left K.property
  refine ⟨p,?_,?_⟩
  · intro C e
    rw [eq ⟨C,e.1⟩]
    exact (ok ⟨C,e.1⟩ e).1
  · intro K e
    dsimp only
    rw [eq K]
    exact ⟨(ok K e).2,(z K e).2⟩

end Ordered
end

/-! A slot is either a local input or a child, stage and ordinal. A missing stage below the highest nonempty stage has one placeholder. -/
section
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

abbrev child := d.order.childId d.J K
abbrev cutOf : ↥(cuts d.s d.Z d.t d.a) := ⟨K.val,(kid_data K).1⟩
abbrev savedAt := fetch d.lib (d.order.key (d.cutOf K))
abbrev maxStage := Records.last K.val (d.prev K.val)
abbrev sitesAt (k : ℕ) := (d.prev K.val k).ids
abbrev Token := Fin d.n ⊕ d.Kid × ℕ × ℕ
def stageNames (k : ℕ) : List d.Token :=
  (List.range (max 1 (d.sitesAt K k).length)).map fun i => .inr (K,k,i)
def stages := List.range' 1 (d.maxStage K)
def family : List d.Token := (d.stages K).flatMap (d.stageNames K)
def tokenList : List d.Token := d.atoms.map Sum.inl ++ d.sons.flatMap d.family

def event : d.Token → d.R
  | .inl i => Records.direct d.s d.Z d.t d.a i
  | .inr (K,k,i) => Records.materialize d.s d.Z d.t d.a d.H K.val (d.prev K.val)
      (k,(d.sitesAt K k)[i]?)

theorem option_eq (l : List (UMP.Selection d.n)) :
    (List.range (max 1 l.length)).map (fun i => l[i]?) =
      if l = [] then [none] else l.map some := by
  split
  · subst l;rfl
  · rename_i e
    rw [max_eq_right (List.length_pos_iff.mpr e)]
    apply List.ext_getElem
    · simp
    intro i _ hi
    rw [List.length_map] at hi
    rw [List.getElem_map,List.getElem_range,List.getElem?_eq_getElem hi,List.getElem_map]

theorem family_eq : (d.family K).map d.event =
    (ladder K.val (d.prev K.val)).map
      (materialize d.s d.Z d.t d.a d.H K.val (d.prev K.val)) := by
  rw [family,ladder,List.map_flatMap,List.map_flatMap]
  congr 1
  funext k
  have eq : (List.range (max 1 (d.sitesAt K k).length)).map
      (fun i => (d.sitesAt K k)[i]?) = options (d.prev K.val) k :=
    option_eq d _
  rw [← eq,stageNames,List.map_map,List.map_map,List.map_map]
  rfl

theorem perm_kids : (d.sons.map (fun k => k.val)).Perm (scheduleWalls d.Small) := by
  apply (List.perm_ext_iff_of_nodup (d.kids.distinct.map (fun _ _ => Subtype.ext))
    (schedule_spec d.Small).2.1).mpr
  intro C
  rw [List.mem_map,← List.mem_toFinset,(schedule_spec _).1]
  refine ⟨?_,fun m => ⟨⟨C,m⟩,d.kids.all _,rfl⟩⟩
  rintro ⟨k,_,rfl⟩
  exact k.property

theorem permutation : (d.tokenList.map d.event).Perm d.canonical := by
  have p : d.atoms.Perm ((directIds d.s d.Z d.t d.a d.H).sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup d.atoms_distinct (Finset.sort_nodup _ _)).mpr
      (fun i => by rw [d.has_atom,Finset.mem_sort])
  rw [tokenList,List.map_append,List.map_map,List.map_flatMap,canonical,Records.table]
  refine List.Perm.append (p.map (Records.direct d.s d.Z d.t d.a)) ?_
  have e := d.perm_kids.flatMap_right (fun C =>
    (ladder C (d.prev C)).map (materialize d.s d.Z d.t d.a d.H C (d.prev C)))
  rw [List.flatMap_map] at e
  exact (List.Perm.flatMap_left _ (fun k _ => List.Perm.of_eq (d.family_eq k))).trans e

/-! The final nonempty stage of each child can be recovered from stored counts. Empty intermediate levels remain in the enumeration. -/
abbrev childOK := (d.order.kid_iff d.J).mp K.property
abbrev correct := d.valid _ (d.childOK K)
abbrev current := d.saved (d.cutOf K) (d.childOK K)
abbrev highId := d.order.key (d.cutOf K)
abbrev drawing (k : ℕ) := (d.savedAt K).1 k

theorem stride_eq : stride d.w = 2*d.a+1 := by
  rw [stride,d.order.ready.grading.chart.height]

theorem stage_bound : d.maxStage K ≤ 2*d.a+1 := by
  have h := (d.correct K).last_le_limit d.c d.good d.bound d.hit (d.cutOf K).property
  have q := Static.limit_clock d.c d.good d.bound d.hit (d.cutOf K).property
  have m := (d.order.ready.grading.chart.birth _ (d.cutOf K).property).1
  exact h.trans (q.trans (by omega))

theorem drawing_count (p : 0 < k) (q : k ≤ 2*d.a+1) :
    (d.drawing K k).1 = (rowAt K.val (d.prev K.val) k).length :=
  ((d.current K).1 k p q).1

theorem count_eq (p : 0 < k) (q : k ≤ d.maxStage K) :
    (d.drawing K k).1 = (d.sitesAt K k).length := by
  rw [d.drawing_count K p (q.trans (d.stage_bound K)),
    rowAt,ite_eq_left (q.trans (last_le _ _))]

def maxRead (w : Atlas F) (l : Library F) (i : ℕ) :=
  largest (findTop l.1 (socket w i)) (fun k => (k:ℤ)) (stride w+1)

theorem high_bound : d.highId K < d.w.1.1.2 := by
  obtain ⟨v,_,q⟩ := d.order.split (d.cutOf K)
  rw [highId,q,d.order.ready.grading.chart.width]
  exact HI.size_id _

theorem maximum : maxRead d.w d.lib (d.child K) = d.maxStage K := by
  have t := top_test (stock := d.lib.1) (d.high_bound K)
  rw [d.stride_eq] at t
  have eq : tops d.w d.lib.1 (d.highId K) = maxRead d.w d.lib (d.child K) :=
    tab_in _ _ (d.high_bound K)
  rw [eq] at t
  obtain ⟨b,e,g⟩ := t
  apply le_antisymm
  · let m := maxRead d.w d.lib (d.child K)
    by_cases p : 0 < m
    · have n : 0 < (d.drawing K m).1 := by
        change (decide (m = 0) || decide (0 < (d.drawing K m).1)) = true at e
        simpa [p.ne'] using e
      rw [d.drawing_count K p b,rowAt] at n
      split at n
      · exact le_last p ‹_› (List.length_pos_iff.mp n)
      · simp at n
    · exact (Nat.eq_zero_of_not_pos p).le.trans (Nat.zero_le _)
  · apply g _ (d.stage_bound K)
    by_cases p : 0 < d.maxStage K
    · have u := d.count_eq K p le_rfl
      have h : 0 < (d.drawing K (d.maxStage K)).1 := by
        rw [u];exact List.length_pos_iff.mpr (last_nonempty p)
      rw [findTop,Bool.or_eq_true];exact .inr (decide_eq_true h)
    · rw [findTop,Bool.or_eq_true];exact .inl (decide_eq_true (Nat.eq_zero_of_not_pos p))

end Task

/-! Scalar operations for a local record. Only a live child slot contributes a nonzero exit. The original supports are kept by reference. -/
section

abbrev Mark := Bool × ℕ × ℕ × ℕ
abbrev Descriptor (F : Type) := Terminal.Entry × (Bool × Bool) × (Sparse F × ℕ) × Sparse F × ℕ

def missing (F : Type) [Field F] : Sparse F := (silent F).2
def nullMark : Mark := (false,0,0,0)
def nullDesc (F : Type) [Field F] : Descriptor F :=
  ((0,0,0,fun _ => 0),(false,false),(missing F,0),missing F,0)

def tipIndex (w : Atlas F) (j : ℕ) := (ticket w.1 (socket w j)).1 - 1
def rootLevel (w : Atlas F) (j : ℕ) := (w.2.2 (tipIndex w j)).toNat
def atNode (w : Atlas F) (i : ℕ) := basePoint (tagAt w i) (1 : F)

def localLine (w : Atlas F) (i : ℕ) : Descriptor F :=
  ((2*i,1,Terminal.single i),(false,false),
   (atNode w (2*i),(w.2.2 (2*i)).toNat),
   atNode w (2*i+1),(w.2.2 (2*i+1)).toNat)

def childLine (w : Atlas F) (x : ℕ) (l : Library F) (j k i : ℕ) : Descriptor F :=
  let z := socket w j
  let q := rootLevel w j+k
  let b := HI.Capture.cell w.1 j (tipIndex w x)
  let a := if k = 1 then if b then missing F else atNode w z else missing F
  let v := (reply (l.1 z k) i).2
  ((2*j+1,k,l.2 z k i),(true,b),(a,2*clock w.1 x+2-q),v,q)

def descriptor (u : Job F) (m : Mark) : Descriptor F :=
  if m.1 then childLine u.1.1.1 u.1.2 u.2 m.2.1 m.2.2.1 m.2.2.2
  else localLine u.1.1.1 m.2.1

namespace Task
variable (d : Task F)
local notation "Δ" => Node d.n d.r d.N ⊕ Node d.n d.r d.N
local notation "Ξ" => UMP.Selection d.n
local notation "ρ" => d.ds.map Step2.pivot
local notation "ζ" => UMP.HI.Config.frozen (Reverse.setup d.s d.Z d.N) d.t d.a
local notation "θ" => d.t.tick d.J.val

def mark : d.Token → Mark
  | .inl i => (false,i.val,1,0)
  | .inr (K,k,i) => (true,d.child K,k,i)

def who : Fin d.n ⊕ d.W → ℕ
  | .inl i => 2*i.val
  | .inr C => if h : C ∈ cuts d.s d.Z d.t d.a then 2*d.order.index ⟨C,h⟩+1 else 1

structure Describes (p : d.R) (v : Descriptor F) : Prop where
  tag : v.1.1 = d.who p.owner
  count : v.1.2.1 = p.index
  payload : ∀ R, p.support = some R → Terminal.Addresses v.1.2.2 R
  bits : v.2.1 = d.flags p
  left : Codes d.s d.Z d.t d.a v.2.2.1.1 p.enter.value
  lo : v.2.2.1.2 = p.enter.grade
  right : Codes d.s d.Z d.t d.a v.2.2.2.1 p.exit.value
  hi : v.2.2.2.2 = p.exit.grade

theorem axis_at {x : Node d.n d.r d.N} (h : HI.Capture.Port d.s d.Z d.t d.a x) :
    Codes d.s d.Z d.t d.a (atNode d.w (HI.ident x)) (Records.axis d.s d.Z x) := by
  rw [atNode,← d.order.ready.address]
  apply codes_single
  unfold Both tagged Named.tag
  cases (Reverse.setup d.s d.Z d.N).base x <;> exact h

theorem atom_spec (i : Fin d.n) : d.Describes (d.event (.inl i)) (descriptor d.job (d.mark (.inl i))) := by
  refine ⟨rfl,rfl,?_,rfl,d.axis_at (.real i false),?_,d.axis_at (.real i true),?_⟩
  · intro R e
    cases e
    exact Terminal.single_ok i
  · exact congrArg Int.toNat (d.order.ready.value _ (.real i false))
  · exact congrArg Int.toNat (d.order.ready.value _ (.real i true))

end Task

end

end

end NR53.Ladder.Wall
