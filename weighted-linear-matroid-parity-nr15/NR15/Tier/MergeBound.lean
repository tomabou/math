import NR15.Tier.Used

/-! The two simultaneous assertions of the active-row bound. The
exceptional case uses the previous geometric calculation. -/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Incidence.Merge
open Finset
variable {C E I : Type} [Fintype C] [Fintype E] [DecidableEq C] [DecidableEq E]
  [DecidableEq I] [Nonempty C] [Nonempty E] (m : Merge C E I)
  (bound : ∀ c, Bound m.col (m.block c) (m.labels c))

include bound in
theorem old_single (c : C) {x : Finset I} (hx : x ∈ m.labels c) :
    ((x ∩ m.root) \ m.cover).card ≤ 1 := by
  obtain ⟨y,hy⟩ := card_pos.mp (bound c).positive
  obtain ⟨hy,p⟩ := mem_filter.mp hy
  apply le_trans _ ((bound c).single x hx)
  apply card_le_card
  intro i hi
  obtain ⟨h,n⟩ := mem_sdiff.mp hi
  obtain ⟨q,t⟩ := mem_inter.mp h
  have hc : i ∈ m.block c := by
    by_contra z
    have a := (m.agree c x hx y hy i z).mp q
    exact n (mem_used.mpr ⟨t,_,m.contains c hy,p,a⟩)
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨q,hc⟩,fun a => n (m.covers c a)⟩

theorem first_col : ∃ e c, m.edge e true ∈ m.labels c ∧ m.edge e false ∈ m.combined := by
  obtain ⟨e,c,d,hc,hd,n⟩ := m.geometry.opposite m.cycle
  change m.owner c e ≠ m.owner d e at n
  by_cases eq : m.owner c e = true
  · exact ⟨e,c,by simpa only [eq] using m.inside c e hc,m.endpoint _ _⟩
  · have t : m.owner d e = true := by
      cases p : m.owner c e <;> cases q : m.owner d e <;> simp_all
    exact ⟨e,d,by simpa only [t] using m.inside d e hd,m.endpoint _ _⟩

include bound in
theorem edge_single (e : E) (a : Bool) :
    ((m.edge e a ∩ m.root) \ m.cover).card ≤ 1 := by
  obtain ⟨f,c,hc,hr⟩ := m.first_col
  apply le_trans _ (m.old_single bound c hc)
  apply card_le_card
  intro i hi
  obtain ⟨h,n⟩ := mem_sdiff.mp hi
  obtain ⟨q,t⟩ := mem_inter.mp h
  have r : i ∉ m.edge f false := fun g => n (mem_used.mpr ⟨t,_,hr,m.side _ _,g⟩)
  have k : i ∈ m.edge f true := by
    by_contra v
    have u := m.total e f i
    cases a <;> simp [bits,r,v,q] at u
  exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨k,t⟩,n⟩

include bound in
theorem payment :
    2*m.cover.card ≤ 3*((rows m.col m.combined).card-1) := by
  have sub : m.cover ⊆ univ.biUnion (fun c => m.cover ∩ m.block c) := by
    intro i h
    obtain ⟨c,k,t⟩ := mem_biUnion.mp (mem_used.mp h).1
    exact mem_biUnion.mpr ⟨c,k,mem_inter.mpr ⟨h,t⟩⟩
  have low := ((card_le_card sub).trans card_biUnion_le).trans
    (sum_le_sum (s := univ) (fun c _ => m.local_pay bound c))
  rw [sum_add_distrib] at low
  have fees : 2 * (∑ c, (m.covered c).card) + 3 * Fintype.card C ≤
      3 * ∑ c, (rows m.col (m.labels c)).card := by
    have v := sum_le_sum (s := univ) (fun c _ =>
      show 2*(m.covered c).card+3 ≤ 3*(rows m.col (m.labels c)).card by
        have a := (bound c).pay
        have b := (bound c).positive
        unfold covered
        omega)
    rw [sum_add_distrib,← mul_sum,← mul_sum,sum_const,card_univ,smul_eq_mul,mul_comm _ 3] at v
    exact v
  have account := m.row_total
  rcases m.geometry.total_odd m.cycle with one|many
  · simp only [one,ite_true,sum_const_zero,add_zero] at low
    omega
  · simp only [ite_eq_right (show m.geometry.totalCost ≠ 1 by omega)] at low
    unfold Geometry.totalCost at many account
    omega

include bound in
theorem pay : Bound m.col m.root m.combined := by
  constructor
  · obtain ⟨e⟩ := ‹Nonempty E›
    exact card_pos.mpr ⟨m.edge e false,mem_filter.mpr ⟨m.endpoint _ _,m.side _ _⟩⟩
  · exact m.payment bound
  · intro x hx
    rcases m.mem_combined.mp hx with ⟨c,h⟩|⟨e,a,rfl⟩
    · exact m.old_single bound _ h
    · exact m.edge_single bound _ _

end NR15.Tier.Incidence.Merge
