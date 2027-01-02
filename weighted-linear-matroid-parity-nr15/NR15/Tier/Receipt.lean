import NR15.Tier.Edit
/-! Compute cardinality, total fee, and the local-to-global label list
on the same compact flip IDs. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Deal
open NR53 NR53.Phys NR53.Skew NR53.Branched Finset NR15.Tier.Stream SignedTerminal Sparse
variable {F : Type} [Field F] [DecidableEq F] (x : Hand F)

def feeAt (i : ℕ) :=
  let c := 2*charge x (idx x i)
  if i < x.1.1.1 then 0-c else c

def charged (L : Mem ℕ) (n : ℕ) :=
  NR53.scan (0:ℤ) (fun i s => s + feeAt x (L i)) n

abbrev Slip := (ℕ × Mem ℕ) × ℤ
def receipt (L : Ids) : Slip :=
  let a := compressed (pairs x) L
  ((a.1,tab 0 a.1 fun i => idx x (a.2 i)),charged x a.2 a.1)

def ledger (y : Output) := tab ((0,fun _ => 0),0) y.1 (fun i => receipt x (y.2 i))

theorem charged_sum (L : Mem ℕ) (n : ℕ) :
    charged x L n = ∑ i ∈ range n, feeAt x (L i) := by
  induction n with
  | zero => simp [charged,NR53.scan]
  | succ n ih =>
    change charged x L n + _ = _
    rw [ih,sum_range_succ]

theorem feeAt_eq (i : Fin (pairs x)) :
    feeAt x i.val = pairFee (selected x) (weight x) i := by
  simp only [zero_sub,feeAt,pairFee,mem_selected,weight,fee]

theorem receipt_toll (L : Ids) : (receipt x L).2 = toll x (touched (pairs x) L) := by
  let N := pairs x
  let g := add N nil L
  have r : support N g = touched N L := by rw [show g = add N nil L from rfl,add_support,nil_support,empty_union]
  have h : Indexed g.2 N g.1 := (nil_valid N).add L
  have eq : univ.image (mapSlot h) = touched N L := by
    rw [← r]
    apply coe_injective
    rw [coe_image,coe_univ,Set.image_univ,map_range]
    rfl
  change charged x g.1.2.1 g.1.1 = toll x (touched N L)
  rw [charged_sum,toll,← eq,sum_image (map_inj h).injOn,
    ← Fin.sum_univ_eq_sum_range (fun i => feeAt x (g.1.2.1 i)) g.1.1]
  exact sum_congr rfl fun i _ => feeAt_eq x (mapSlot h i)

theorem ledger_toll (y : Output) (i : Fin y.1) :
    (ledger x y i.val).2 = toll x (labels (pairs x) y i) := by
  rw [ledger,tab_in _ _ i.isLt]
  exact receipt_toll x _

theorem ledger_card (y : Output) (i : Fin y.1) :
    (ledger x y i.val).1.1 = (labels (pairs x) y i).card := by
  rw [ledger,tab_in _ _ i.isLt]
  exact (compress_valid _ _).2

theorem ledger_global {p : ℕ} (g : Fin (pairs x) ↪ Fin p)
    (h : ∀ i, idx x i.val = (g i).val) (y : Output) (i : Fin y.1) :
    touched p (ledger x y i.val).1 = (labels (pairs x) y i).map g := by
  let L := y.2 i.val
  let e := compressed (pairs x) L
  have d : ∀ i < e.1, e.2 i < pairs x := fun _ t =>
    (((nil_valid (pairs x)).add L).lower _ t).1
  have a : labels (pairs x) y i = touched (pairs x) e := (compress_valid _ _).1.symm
  rw [ledger,tab_in _ _ i.isLt,a]
  ext j
  rw [mem_touch,mem_map]
  change (∃ k, k < e.1 ∧ tab 0 e.1 (fun j => idx x (e.2 j)) k = j.val) ↔ _
  constructor
  · rintro ⟨k,t,b⟩
    rw [tab_in _ _ t] at b
    exact ⟨⟨e.2 k,d _ t⟩,mem_touch.mpr ⟨k,t,rfl⟩,Fin.ext ((h _).symm.trans b)⟩
  rintro ⟨i,m,rfl⟩
  obtain ⟨k,t,b⟩ := mem_touch.mp m
  exact ⟨k,t,by rw [tab_in _ _ t,b,h]⟩

end NR15.Tier.Deal
