import LDMI.Pinned

/-! One root, a collection of complete pairs, and one missing vertex.
The cost identity works before and after adding unused auxiliary pairs. -/
open Finset
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {z : Site V} {x y i j k h u v s : V} {d : Dual V W} {A : Mat V K}
  {Q P S J L T G : Finset V}
set_option linter.unusedSectionVars false

structure Account (I : Problem V K W) (r : State V K W) (z : Site V) (s x : V) (Q : Finset V)
    : Prop extends Focus I r z where
  root : s ∈ z.roots r I.f
  sub : Q ⊆ z.core r I.f
  pack : Packed I.f r.d (z.labels r) Q
  mem : x ∈ Q

theorem Focus.tax (a : Focus I r z) (sub : P ⊆ z.room r I.f) (e : P.card % 2 = 0) :
    r.d.tax P = ∑ k ∈ z.labels r, if (P ∩ r.d.inside k).card % 2 = 1 then r.d.q k else 0 := by
  apply Eq.symm
  apply sum_subset (z.label_sub r)
  intro k hk n
  by_cases sky : k ∈ z.sky r
  · rw [inter_eq_left.mpr (sub.trans (a.sky_room sky)),e,if_neg (by decide)]
  have v := (a.off hk sky n).symm.mono sub (r.d.under k)
  rw [disjoint_iff_inter_eq_empty.mp v]; simp

theorem Frame.Ok.decomp {f : Frame V} (a : f.Ok) (p : Paired f.mate Q)
    (sub : Q ⊆ f.real ∪ f.aux J) :
    Q = Q ∩ f.real ∪ f.aux (J ∩ Q) := by
  ext i
  have g : i ∈ Q ↔ f.mate i ∈ Q := ⟨fun h => p.mem h,fun h => a.inv i ▸ p.mem h⟩
  have h : i ∈ Q → i ∈ f.real ∨ i ∈ f.aux J := fun e => mem_union.mp (sub e)
  simp only [mem_union,mem_inter,a.aux_iff] at h ⊢
  tauto

namespace Account
variable (a : Account I r z s x Q)
include a
local notation "P0" => Finset.erase (insert s Q) x
local notation "J0" => z.labels r

theorem free : s ∉ Q := fun e => disjoint_left.mp a.split a.root (a.sub e)
theorem whole : insert s Q ⊆ z.room r I.f :=
  insert_subset (a.toFocus.roots a.root) (a.sub.trans a.core)
theorem room0 : P0 ⊆ z.room r I.f := (erase_subset ..).trans a.whole
theorem even : (P0).card % 2 = 0 := by
  rw [card_erase_of_mem (mem_insert_of_mem a.mem),card_insert_of_notMem a.free,Nat.add_sub_cancel]
  exact a.pack.paired.even

theorem parts : Q = Q ∩ I.f.real ∪ I.f.aux (J0 ∩ Q) :=
  a.lam.ok.decomp a.pack.paired
    (a.sub.trans (union_subset_union (z.real_sub r I.f) (Subset.refl _)))

theorem tax_one (hk : k ∈ J0) :
    (if (P0 ∩ r.d.inside k).card % 2 = 1 then r.d.q k else 0) +
    (if x ∈ r.d.inside k then r.d.q k else 0) =
    (if k ∈ Q then r.d.q k else 0) := by
  have hs : s ∉ r.d.inside k := fun e => a.no_root hk a.root (r.d.under _ e)
  rw [show P0 ∩ r.d.inside k = (Q ∩ r.d.inside k).erase x by grind]
  by_cases h : k ∈ Q
  · rw [if_pos h]
    have u0 := (a.pack.paired.inter (a.lam.paired k (z.label_sub r hk))).even
    have n : k ∉ Q ∩ r.d.inside k := fun e =>
      a.lam.out _ (z.label_sub r hk) (mem_inter.mp e).2
    rw [show Q ∩ r.d.bag k = insert k (Q ∩ r.d.inside k) by grind,card_insert_of_notMem n] at u0
    by_cases v0 : x ∈ r.d.inside k
    · have m := mem_inter.mpr ⟨a.mem,v0⟩
      have pos := card_pos.mpr (show (Q ∩ r.d.inside k).Nonempty from ⟨x,m⟩)
      rw [card_erase_of_mem m,if_neg (by omega),if_pos v0,zero_add]
    rw [erase_eq_of_notMem (by grind),if_pos (by omega),if_neg v0,add_zero]
  have u : Q ∩ r.d.inside k = ∅ :=
    not_nonempty_iff_eq_empty.mp (fun m => h (a.pack.covers k hk m))
  have n : x ∉ r.d.inside k := fun e => h (a.pack.covers k hk ⟨x,mem_inter.mpr ⟨a.mem,e⟩⟩)
  simp [u,n,h]

theorem tax_eq : r.d.tax P0 + (∑ k ∈ J0, if x ∈ r.d.inside k then r.d.q k else 0) =
    ∑ k ∈ J0 ∩ Q, r.d.q k := by
  rw [a.toFocus.tax a.room0 a.even,← sum_add_distrib,show J0 ∩ Q = (J0).filter (· ∈ Q) by ext; simp,
    sum_filter]
  exact sum_congr rfl fun _ hk => a.tax_one hk

theorem val_eq : r.d.value P0 + r.d.a x =
    r.d.a s + (r.d.value (Q ∩ I.f.real) + ∑ k ∈ J0 ∩ Q, r.d.q k) := by
  have sub : J0 ∩ Q ⊆ r.d.cuts := inter_subset_left.trans (z.label_sub r)
  have v0 := sub.trans a.lam.bank
  have disj : Disjoint (Q ∩ I.f.real) (I.f.aux (J0 ∩ Q)) :=
    (a.lam.ok.aux_real v0).symm.mono_left inter_subset_right
  have e : r.d.value (I.f.aux (J0 ∩ Q)) = ∑ k ∈ J0 ∩ Q, r.d.q k := by
    rw [Dual.value,a.lam.ok.sum_aux v0]
    exact sum_congr rfl fun k hk => a.bal.bud _ (sub hk)
  rw [← e,Dual.value,sum_erase_add _ _ (mem_insert_of_mem a.mem),sum_insert a.free,
    Dual.value,Dual.value,← sum_union disj,← a.parts]

theorem gap : r.d.value P0 - r.d.tax P0 =
    r.d.a s + r.d.value (Q ∩ I.f.real) - r.d.rate J0 x := by
  rw [Dual.rate]; linarith only [a.tax_eq,a.val_eq]

theorem complete : Reg r.A (insert s (Q ∩ I.f.real ∪ I.f.aux J0) |>.erase x) ↔
    Reg r.A P0 := by
  have lv := a.room0.trans a.room_live
  have ap : ∀ k ∈ J0 \ Q, Disjoint P0 (r.d.bag k) := by
    intro k hk
    obtain ⟨l,n⟩ := mem_sdiff.mp hk
    have u := a.no_root l a.root
    apply disjoint_left.mpr
    intro i hi g
    have p := (mem_insert.mp (mem_erase.mp hi).2).resolve_left (by grind)
    have e := (Dual.mem_bag.mp g).resolve_left (by grind)
    exact n (a.pack.covers k l ⟨i,mem_inter.mpr ⟨p,e⟩⟩)
  have e : I.f.aux J0 = I.f.aux (J0 \ Q) ∪ I.f.aux (J0 ∩ Q) := by
    rw [← I.f.aux_union,show (J0 \ Q) ∪ (J0 ∩ Q) = J0 by grind]
  have no : x ∉ I.f.aux (J0 \ Q) := by
    rw [a.lam.ok.aux_iff]
    have := a.mem
    have := a.pack.paired.mem a.mem
    grind
  have bp := a.parts
  rw [show (insert s (Q ∩ I.f.real ∪ I.f.aux J0)).erase x = I.f.aux (J0 \ Q) ∪ P0 by
      rw [e]; grind]
  exact a.toOrdinary.complete_aux (sdiff_subset.trans (z.label_sub _)) lv ap

end Account
end LDMI
