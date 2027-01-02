import NR15.Root.Trim

/-! Connecting the low-degree traversal to the live heavy-chain arrays. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Chain
open NR53 NR15.Run Finset RangeCheck Many
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Sides Bank}

  {x : Surface F} {δ : I → Finset I}
  {A : Finset I}

def heaps (x : Surface F) := Stack.spread (listAll x) (fun _ => Stack.zero) (heap x)
def both (x : Surface F) (i : ℕ) := Stack.cat (heap x i) (near x i)
def joined (x : Surface F) := Stack.spread (listAll x) (fun _ => Stack.zero) (both x)
def stencil (x : Surface F) : Layers.Stencil F :=
  (((grid x,heaps x),near x),joined x,col x,cap x)
def allowance (x : Surface F) (a j : ℕ) :=
  min (cap x) (3*a/opposite x (j-1))

theorem Prepared.charge (p : Prepared K L e χ U k x δ) (a : ℕ) (i : I) :
    allowance x a (e i+1) ≤ 2*per x χ a i := by
  rw [allowance,Nat.add_sub_cancel,opposite,p.color]
  refine (min_le_right ..).trans ?_
  have y := large (a:=a) (p.positive (!(χ i)))
  exact le_of_lt ((Nat.div_lt_iff_lt_mul (p.positive _)).mpr (by
    rw [mul_assoc,per]
    omega))

theorem Prepared.short (p : Prepared K L e χ U k x δ) (g : i ∈ small K χ x a) :
    (heap x (e i)).1 ≤ allowance x a (e i+1) := by
  have y := (mem_filter.mp g).2
  rw [← p.degree i] at y
  rw [allowance,Nat.add_sub_cancel]
  exact le_min ((p.hood i).2.trans_le ((card_le_card (image_mono _
    (subset_univ _))).trans p.size))
    ((Nat.le_div_iff_mul_le (p.positive _)).mpr y)

theorem Prepared.low_ready (p : Prepared K L e χ U k x δ)
    (s : ∀ i j, K i j = -K j i) (q : Layers.Symmetric δ)
    (g : A ⊆ Chain.small K χ x a) :
    Layers.Valid K L δ e χ (stencil x) (allowance x a) A := by
  have c (i) : Layers.contact (Chain.stencil x) (e i) = heap x (e i) :=
    Stack.spread_on (p.present _)
  refine ⟨p.white,⟨fun i _ => p.matrix i,?_⟩,?_,p.star,p.inj,fun i _ => p.corners i,
    ?_,p.color,?_,p.size⟩
  · intro i _
    change Stack.Names e (Layers.contact _ _) _
    rw [c]
    exact (p.hood i).1
  · intro i j h
    rcases mem_union.mp h with y|y
    · exact mem_union_left _ (mem_hits.mpr (by rw [s,neg_ne_zero]; exact mem_hits.mp y))
    exact mem_union_right _ (q _ _ y)
  · intro i _
    rw [c]
    exact Stack.spread_on (p.present _)
  intro i h j _ d
  rw [c]
  have r := p.short (g h)
  simpa [allowance,opposite,p.color,d] using r

theorem Prepared.sizes (p : Prepared K L e χ U k x δ) (a : ℕ) (A : Finset I) :
    Layers.units (Chain.stencil x) (allowance x a) e A ≤
      Layers.limit (cap x) ∧
    Layers.units (Chain.stencil x) (allowance x a) e A ≤ 3*total x χ a := by
  have q := sum_le_sum_of_subset (f:=fun i => Layers.unit (Chain.stencil x)
    (allowance x a) (e i)) (subset_univ A)
  suffices (∑ i, Layers.unit (Chain.stencil x) (allowance x a) (e i)) ≤ Layers.limit (cap x)
      ∧ (∑ i, Layers.unit (Chain.stencil x) (allowance x a) (e i)) ≤ 3*total x χ a from
    ⟨q.trans this.1,q.trans this.2⟩
  have h : (∑ i, allowance x a (e i+1)) ≤ Fintype.card I*cap x :=
    (sum_le_sum (s:=univ) (fun i _ => show allowance x a (e i+1) ≤ cap x from min_le_left ..)).trans
      (by simp)
  have t := sum_le_sum (s:=univ) (fun i _ => p.charge a i)
  rw [← mul_sum] at t
  have c := p.all.2.trans_le p.size
  rw [← p.size_eq] at h
  simp only [Layers.unit,sum_add_distrib,sum_const,card_univ,smul_eq_mul,mul_one,
    ← p.size_eq]
  change ((listAll x).1 + ∑ i, (near x (e i)).1) + _ ≤ _ ∧
    ((listAll x).1 + ∑ i, (near x (e i)).1) + _ ≤ _
  rw [Layers.limit,mul_add,mul_comm (cap x) 3,total]
  have m := Nat.mul_le_mul_right (cap x) c
  have b := p.sparse
  omega

end NR15.Root.DNS.Chain
