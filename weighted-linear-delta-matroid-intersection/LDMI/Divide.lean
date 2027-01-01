import LDMI.Split

/-! Preservation of parity, tax, uniqueness, and unused tip zeros in
one subdivision. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {c : V → V} {u : Wide V K W} {x i j k h b : V} {P J : Finset V}
set_option linter.unusedSectionVars false

namespace Split
variable (g : Split I r P c J u b x)
include g
local notation "β" => c b
local notation "τ" => c (I.f.mate b)
local notation "H" => r.d.wing I.f c b
local notation "D" => r.d.lifted I.f c u.a
local notation "v" => u.divide r.d I.f c P J b x
local notation "D1" => r.d.lifted I.f c (Wide.a v)
local notation "L" => I.f.wide c (r.live I.f) J
local notation "T" => I.f.wide c P J
local notation "T1" => I.f.wide c P (insert b J)

theorem bt_out : β ∉ insert τ T := by
  have n := g.ne
  have p : β ∉ T := fun h => g.nb (g.large h)
  grind
theorem t_out : τ ∉ T := fun h => g.nt (g.large h)
theorem large1 : T1 ⊆ I.f.wide c (r.live I.f) (insert b J) :=
  I.f.wide_mono _ g.sub (Subset.refl _)

theorem new_parity (hk : k ∈ r.d.cuts) :
    (T1 ∩ r.d.wing I.f c k).card % 2 = 1 ↔ k ∈ P ∧ k ∉ insert b J := by
  rw [Frame.wide_insert,parity_insert g.bt_out,parity_insert g.t_out]
  simp only [g.mir.wing g.b_aux,g.mir.wing g.t_aux,g.old.lam.tip_iff hk g.cut]
  have h := g.parity k hk
  by_cases e : b = k
  · subst k
    have old := h.mpr ⟨g.used,g.fresh⟩
    simp only [g.old.lam.out _ g.cut,ite_false,true_or,ite_true,mem_insert,not_true_eq_false,
      and_false,iff_false]
    omega
  · simp only [mem_insert,e,Ne.symm e,false_or]
    rw [← h]
    by_cases q : b ∈ r.d.inside k <;> simp only [q,if_true,if_false] <;> omega

theorem value : (D1).value T1 = -r.d.q b + (D).value T := by
  have same : ∑ i ∈ T, (v).a i = ∑ i ∈ T, u.a i :=
    sum_congr rfl fun _ hi => g.price_old (g.large hi)
  change ∑ i ∈ T1, (v).a i = -r.d.q b + ∑ i ∈ T, u.a i
  rw [Frame.wide_insert,sum_insert g.bt_out,sum_insert g.t_out,← add_assoc,g.pair,same]

theorem tax : (D1).tax T1 = -r.d.q b + (D).tax T := by
  let w := fun (R : Finset V) (k : V) =>
    if (R ∩ r.d.wing I.f c k).card % 2 = 1 then r.d.q k else 0
  change ∑ k ∈ r.d.cuts, w T1 k = -r.d.q b + ∑ k ∈ r.d.cuts, w T k
  have same : ∑ k ∈ r.d.cuts.erase b, w T1 k = ∑ k ∈ r.d.cuts.erase b, w T k := by
    refine sum_congr rfl ?_
    intro k hk
    obtain ⟨n,m⟩ := mem_erase.mp hk
    simp only [w,g.new_parity m,g.parity k m,mem_insert,n,false_or]
  have yes : w T b = r.d.q b := if_pos ((g.parity _ g.cut).mpr ⟨g.used,g.fresh⟩)
  have no : w T1 b = 0 := if_neg (by rw [g.new_parity g.cut]; simp)
  rw [← sum_erase_add _ (w T1) g.cut,← sum_erase_add _ (w T) g.cut,no,yes,same]
  ring

theorem new_eq : (D1).value T1 = (D1).tax T1 := by rw [g.value,g.tax,g.eq]

theorem closed (n : V → V) (hn : Match (Edge (v).A) (insert β (insert τ T)) n) :
    Paired n (insert τ (T ∩ H)) := by
  rw [← Frame.wide_insert] at hn
  have e := (g.new_valid.eq_iff g.large1 hn).mp g.new_eq
  have even : (T1 ∩ H).card % 2 ≠ 1 := by rw [Ne,g.new_parity g.cut]; simp
  have a : Paired n (T1 ∩ H) := e.closed (h := b) g.pos even
  have q : β ∉ H := (g.mir.wing g.b_aux).not.mpr (g.old.lam.out _ g.cut)
  have p : τ ∈ H := (g.mir.wing g.t_aux).mpr (g.old.lam.tip g.cut)
  rwa [Frame.wide_insert,show insert β (insert τ T) ∩ H = insert τ (T ∩ H) by grind] at a

theorem rigid1 : Rigid (Edge (v).A) T1 (v).m := by
  rw [Frame.wide_insert]
  exact g.unique.cleave g.alt g.port (fun h => g.nb (g.large h)) g.t_out g.ne g.closed

theorem zero1 (hk : k ∈ r.d.cuts) (n : k ∉ P) (hi : i ∈ T1) :
    (v).A (I.f.mate k) i = 0 := by
  have lt := g.before (g.old.tip_live hk)
  have h := g.zero _ hk n
  rw [Frame.wide_insert,mem_insert,mem_insert] at hi
  rcases hi with he|he|hi
  · subst i
    apply g.new_alt.rev
    rw [g.e_b lt,g.alt.rev (h x g.left),ite_self]
  · subst i
    apply g.new_alt.rev
    rw [g.e_t lt,g.alt.rev (h _ g.right),ite_self]
  rw [g.e_old lt (g.large hi)]; exact h _ hi

theorem board : Board I r P c (insert b J) v := by
  refine ⟨g.toPrepared,g.mir,insert_subset (mem_inter.mpr ⟨g.pos,g.used⟩) g.part,
    g.new_alt,g.new_valid,fun _ hi _ hj =>
      (g.e_old (g.before hi) (g.before hj)).trans (g.fixed _ hi _ hj),
    fun _ hi => (g.price_old (g.before hi)).trans (g.price _ hi),?_,
    fun _ hk hn _ hi => g.zero1 hk hn hi,g.rigid1,g.new_eq,fun _ hk => g.new_parity hk⟩
  intro k hk
  rcases mem_insert.mp hk with rfl|hk
  · exact g.pair
  have sub : (I.f.aux J).image c ⊆ L := subset_union_right
  rw [g.price_old (sub (mem_image_of_mem _ (I.f.aux_bud hk))),
    g.price_old (sub (mem_image_of_mem _ (I.f.aux_tip hk))),g.clone k hk]

end Split
end LDMI
