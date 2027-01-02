import NR15.Flag.RidgeFlow
/-! Every axis belongs to linearly many compressed slots in
the tall-depth parameter plus the rank split threshold. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Ridge
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open NR15.Tier.Fold
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b N R H h : ℕ}
  {x : Cabinet F} {i j : Fin n}
  {q r s : Slot x} {p : Level.Sound n x}

def point (p : Level.Sound n x) (q : Slot x) : Node n := (hub p q,top q)

theorem pointed (p : Level.Sound n x) : Function.Injective (point p) := by
  intro q r t
  have e : top q = top r := congrArg Prod.snd t
  exact common p le_rfl (depth p q) e.ge (e.le.trans (depth p r)) (congrArg Prod.fst t)

theorem present (u : Ordered.Growing n x 0) (p : Level.Sound n x) (q : Slot x) :
    point p q ∈ nodes n x := by
  have d := wide (p:=p) le_rfl (depth p q)
  exact mem_nodes.mpr ⟨u _ (Nat.zero_le _) _ d,d⟩

def span (H h : ℕ) := H+2*(2*(h+1)+1)

theorem few (u : Ordered.Growing n x 0) (v : tall N R h H n x) (w : 0 < N)
    (p : Level.Sound n x) (i : Fin n) : #(height p i) ≤ span H h := by
  have s := low p i (2*(h+1))
  let y := height p i
  let t := y.filter (fun q => ¬dark p q ≤ 2*(h+1))
  have e : #t ≤ H := by
    refine le_trans (card_le_card_of_injOn (point p) ?_ (pointed p).injOn) (v i)
    intro q a
    obtain ⟨b,c⟩ := mem_filter.mp a
    have f := Nat.mul_lt_mul_of_pos_left (lt_of_not_ge c) w
    refine mem_filter.mpr ⟨present u p _,(mem_filter.mp b).2,?_⟩
    change 2*N*(h+1) < N*dark p q + _
    rw [Nat.mul_comm 2 N,Nat.mul_assoc]
    exact f.trans_le (Nat.le_add_right ..)
  have a := card_filter_add_card_filter_not (s:=y) (fun q => dark p q ≤ 2*(h+1))
  unfold t y at *
  unfold span
  omega

theorem budget (u : Ordered.Growing n x 0) (v : tall N R h H n x) (w : 0 < N)
    (p : Level.Sound n x) : (∑ q, #(Body p q)) ≤ n * span H h := by
  have e : ∑ q, #(Body p q) = ∑ i, #(height p i) := by
    simp only [height,card_filter]
    rw [sum_comm (s:=univ (α:=Fin n))]
    simp only [← card_filter,filter_mem_eq_inter,univ_inter]
  rw [e]
  simpa using sum_le_sum (s:=univ) (fun i _ => few u v w p i)

theorem positive (p : Level.Sound n x) (q : Slot x) : 0 < dark p q := by
  obtain ⟨i,v,w⟩ := Seen.row .self
    ((Level.layers p.own p.order _).tree _ ⟨_,in_body.mp (home p q)⟩)
    (wide le_rfl (depth p q))
  exact card_pos.mpr ⟨i,mem_filter.mpr ⟨in_body.mpr v,Level.row_iff.mp w⟩⟩

theorem cap (p : Level.Sound n x) (q : Slot x) : rank p q ≤ 2*logFactor n := by
  have t : shade p q ≤ lev p q := Nat.log_mono_right
    (card_le_card (filter_subset _ _))
  unfold rank
  have := lev_le p q
  omega

end NR15.Flag.Aux.Ridge

