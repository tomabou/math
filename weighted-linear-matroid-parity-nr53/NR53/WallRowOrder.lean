import NR53.WallSlotRead

/-! The branch, entrance and shared pivot are read from their actual log addresses, including inheritance by a direct child. -/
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

abbrev addressOf (J : ↥(cuts d.s d.Z d.t d.a)) := d.order.index J
abbrev topId := tipIndex d.w d.idx

theorem tip_at (J : ↥(cuts d.s d.Z d.t d.a)) :
    tipIndex d.w (d.addressOf J) = HI.ident (lookupTip d.s d.Z d.t d.a J.val) :=
  d.order.tip_key (J := J) (split_read d.c J.property)

theorem root_at (J : ↥(cuts d.s d.Z d.t d.a)) :
    rootLevel d.w (d.addressOf J) = beginAt d.s d.Z d.t d.a J.val := by
  rw [rootLevel,d.tip_at]
  exact congrArg Int.toNat (d.order.ready.value _ (.tip _ (split_read d.c J.property).1))

theorem axis_root :
    Codes d.s d.Z d.t d.a (atNode d.w d.topId) (axis d.s d.Z (λ₀)) := by
  rw [show d.topId = HI.ident (λ₀) from d.tip_at d.J]
  exact d.axis_at (.tip _ (split_read d.c d.cut).1)

theorem axis_bud :
    Codes d.s d.Z d.t d.a (atNode d.w (socket d.w (d.child K)))
      (axis d.s d.Z (wallBud d.s d.Z d.t d.a K.val)) := by
  have e := split_read d.c (d.cutOf K).property
  change Codes _ _ _ _ (atNode d.w (d.order.key (d.cutOf K))) _
  rw [d.order.split_key e]
  exact d.axis_at (.bud _ e.1)

theorem inherited :
    HI.Capture.cell d.w.1 (d.child K) d.topId = decide ((λ₀) ∈ K.val) := by
  rw [show d.topId = HI.ident (λ₀) from d.tip_at d.J]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact (d.order.where_at (d.cutOf K)).2 (λ₀)

theorem child_grade :
    rootLevel d.w (d.child K) = beginAt d.s d.Z d.t d.a K.val :=
  d.root_at (d.cutOf K)

theorem child_entrance (k : ℕ) :
    Codes d.s d.Z d.t d.a
      (if k = 1 then if HI.Capture.cell d.w.1 (d.child K) d.topId then missing F
      else atNode d.w (socket d.w (d.child K)) else missing F)
      (entrance d.s d.Z d.t d.a d.H K.val k).value := by
  simp only [d.inherited,decide_eq_true_eq,entrance]
  split
  · split
    · exact codes_zero _
    · exact d.axis_bud K
  · exact codes_zero _

/-! Each occupied exit retrieves exactly its support and vector. A gap is represented by the zero vector. -/
theorem drawn (p : 0 < k) (q : k ≤ d.maxStage K) :
    OnList d.s d.Z d.t d.a (d.drawing K k) (d.sitesAt K k) (readRow (d.prev K.val)) := by
  have h := (d.current K).1 k p (q.trans (d.stage_bound K))
  rw [rowAt,ite_eq_left (q.trans (last_le _ _))] at h
  exact h

theorem content (p : 0 < k) (q : k ≤ d.maxStage K) (h : i < (d.sitesAt K k).length) :
    Terminal.Addresses ((d.savedAt K).2 k i) (d.sitesAt K k)[i] ∧
    Codes d.s d.Z d.t d.a ((d.drawing K k).2 i).2
      ((d.prev K.val k).read (d.sitesAt K k)[i]) := by
  have y := (d.drawn K p q).2 i h
  have v := d.correct K k p (q.trans (last_le _ _))
  have e : (d.sitesAt K k)[i].card = k := (v.actual _ (List.getElem_mem _)).2
  have ne : (d.sitesAt K k)[i] ≠ ∅ := Finset.card_pos.mp (by omega) |>.ne_empty
  refine ⟨Terminal.Addresses.of_lists ((d.current K).2 k p (q.trans (d.stage_bound K))
    i (by change i < (d.drawing K k).1;rw [d.count_eq K p q];exact h)) y.1,?_⟩
  have t := y.2
  rw [readRow,ite_eq_right ne,e] at t
  exact t

theorem payload (p : 0 < k) (q : k ≤ d.maxStage K) (R : Ξ)
    (e : (d.sitesAt K k)[i]? = some R) : Terminal.Addresses ((d.savedAt K).2 k i) R := by
  by_cases h : i < (d.sitesAt K k).length
  · rw [List.getElem?_eq_getElem h] at e
    cases e
    exact (d.content K p q h).1
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at e
    contradiction

theorem output_at (p : 0 < k) (q : k ≤ d.maxStage K)
    (m : i < max 1 (d.sitesAt K k).length) :
    Codes d.s d.Z d.t d.a (reply (d.drawing K k) i).2
      (Records.column (d.prev K.val) k (d.sitesAt K k)[i]?) := by
  rw [reply,d.count_eq K p q]
  split
  · rename_i h
    rw [List.getElem?_eq_none (by omega : (d.sitesAt K k).length ≤ i),Records.column]
    exact codes_zero _
  · have e : i < (d.sitesAt K k).length := by omega
    rw [List.getElem?_eq_getElem e,Records.column]
    exact (d.content K p q e).2

/-! All materialized records have the correct owner, ordinal, support, grades, directions and inheritance bit. -/
theorem child_spec (p : 0 < k) (q : k ≤ d.maxStage K)
    (m : i < max 1 (d.sitesAt K k).length) :
    d.Describes (d.event (.inr (K,k,i))) (descriptor d.job (d.mark (.inr (K,k,i)))) := by
  change d.Describes (Records.materialize _ _ _ _ _ _ _ _)
    (childLine d.w d.idx d.lib (d.child K) k i)
  refine ⟨?_,rfl,d.payload K p q,?_,d.child_entrance K k,?_,d.output_at K p q m,?_⟩
  · change 2*d.child K+1 = d.who (.inr K.val)
    rw [who,dite_eq_left (d.cutOf K).property]
    rfl
  · exact congrArg (Prod.mk true) (d.inherited K)
  · change 2*clock d.w.1 d.idx + 2 - (rootLevel d.w (d.child K) + k) =
      (entrance d.s d.Z d.t d.a d.H K.val k).grade
    rw [d.child_grade,idx,← (d.order.where_at d.J).1,entrance]
    split
    · split <;> rfl
    · rfl
  · exact congrArg (· + k) (d.child_grade K)

theorem token_spec (x : d.Token) (m : x ∈ d.tokenList) :
    d.Describes (d.event x) (descriptor d.job (d.mark x)) := by
  rcases List.mem_append.mp m with g|g
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp g
    exact d.atom_spec i
  obtain ⟨C,_,l⟩ := List.mem_flatMap.mp g
  obtain ⟨k,h,a⟩ := List.mem_flatMap.mp l
  obtain ⟨i,v,rfl⟩ := List.mem_map.mp a
  obtain ⟨z,b,rfl⟩ := List.mem_range'.mp h
  exact d.child_spec C (by omega) (by omega) (List.mem_range.mp v)

theorem genuine (x : d.R) (m : x ∈ d.canonical) :
    ∀ C, x.owner = .inr C → C ∈ cuts d.s d.Z d.t d.a := by
  rcases (mem_table d.c d.cut).mp m with ⟨i,_,rfl⟩|⟨C,h,k,a,_,rfl⟩
  · intro _ e;cases e
  intro L e
  have q : C = L := Sum.inr.inj e
  exact q ▸ h.1

theorem owner_inj (x : d.R) (m : x ∈ d.canonical) (y : d.R) (p : y ∈ d.canonical)
    (e : d.who x.owner = d.who y.owner) : x.owner = y.owner := by
  cases u : x.owner with
  | inl i =>
    rw [u,who] at e
    cases v : y.owner with
    | inl j => rw [v,who] at e;exact congrArg Sum.inl (Fin.ext (by omega))
    | inr C => rw [v,who,dite_eq_left (d.genuine _ p C v)] at e;omega
  | inr C =>
    have b := d.genuine _ m C u
    rw [u,who,dite_eq_left b] at e
    cases v : y.owner with
    | inl j => rw [v,who] at e;omega
    | inr L =>
      have f := d.genuine _ p L v
      rw [v,who,dite_eq_left f] at e
      have a : d.order.index ⟨C,b⟩ = d.order.index ⟨L,f⟩ := by omega
      exact congrArg (fun z => Sum.inr (Subtype.val z)) (d.order.index_inj a)

/-! Storage order is a permutation of the certified table. Each array index has the indicated record and represents the same mathematical input. -/
def arranged : Task F :=
  { d with rows := d.tokenList.map d.event
           inside := fun _ => d.permutation.mem_iff.mp
           cover := fun _ => d.permutation.mem_iff.mpr }

abbrev marks := Reel.image nullMark d.mark d.tokenList
def sheets := Reel.image (nullDesc F) (fun u => descriptor d.job (d.mark u)) d.tokenList
def items (i : ℕ) := (Reel.read d.sheets i).1
def colors (i : ℕ) := (Reel.read d.sheets i).2.1

theorem length_eq : d.arranged.m = d.tokenList.length := List.length_map _

theorem index_desc (i : Fin d.arranged.m) :
    d.Describes (d.arranged.rows.get i) (Reel.read d.sheets i.val) := by
  have l : i.val < d.tokenList.length := i.isLt.trans_eq d.length_eq
  rw [sheets,Reel.read_at l]
  have h : i.val < (d.tokenList.map d.event).length := by rw [List.length_map];exact l
  change d.Describes ((d.tokenList.map d.event)[i.val]'h) _
  rw [List.getElem_map]
  exact d.token_spec _ (List.getElem_mem _)

def tickets : d.arranged.Tickets where
  key := d.who
  items := tab (nullDesc F).1 d.sheets.1 d.items
  inj := fun x p y q e =>
    d.owner_inj x (d.arranged.inside _ p) y (d.arranged.inside _ q) e
  first i := by
    rw [tab_in _ _ (show i.val < d.sheets.1 from i.isLt.trans_eq d.length_eq)]
    exact (d.index_desc i).tag
  second i := by
    rw [tab_in _ _ (show i.val < d.sheets.1 from i.isLt.trans_eq d.length_eq)]
    exact (d.index_desc i).count
  ids i := by
    rw [tab_in _ _ (show i.val < d.sheets.1 from i.isLt.trans_eq d.length_eq)]
    exact (d.index_desc i).payload

end Task

end NR53.Ladder.Wall
