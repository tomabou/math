import LDMI.Shift

/-! Recover all ordinary invariants except the special form of the two
rows at a cut. No hypothesis on the normal form after a large pivot
is used to prove any prefix minor regular. -/
open Finset
open scoped symmDiff
namespace LDMI
variable {V K W : Type*} [DecidableEq V] [Fintype V] [Field K] [Field W]
  [LinearOrder W] [IsStrictOrderedRing W] {I : Problem V K W} {r : State V K W}
  {c : V → V} {u : Wide V K W} {x i j k h b : V} {P J X G : Finset V}
  {l : V → ℕ} {B : Mat V K}
set_option linter.unusedSectionVars false

structure Raw (I : Problem V K W) (r : State V K W) : Prop where
  good : I.Good
  req : r.S ⊆ I.f.req
  choice : I.Choice r.F
  alt : Alt r.A
  lam : Lam I.f r.d
  repr : Represents I r
  bal : Balanced I r
  valid : r.d.Valid r.A (r.live I.f)
  pos : ∀ k ∈ r.d.cuts, 0 < r.d.q k
  rich : ∀ k ∈ r.d.cuts, Rich I.f r.d k

theorem Raw.ordinary (g : Raw I r) (n : Normal I.f r.d r.A (r.live I.f)) : Ordinary I r :=
  ⟨g.good,g.req,g.choice,g.alt,g.lam,g.repr,n,g.bal,g.valid⟩

theorem Raw.body (g : Raw I r) (hk : k ∈ r.d.cuts) : r.d.inside k ⊆ r.live I.f :=
  ((r.d.under k).trans (g.lam.sub k hk)).trans subset_union_left

theorem Raw.bud_live (_g : Raw I r) (hk : k ∈ r.d.cuts) : k ∈ r.live I.f :=
  mem_union_left _ (mem_union_right _ (I.f.aux_bud hk))

namespace Shift
variable (a : Shift I r P c l u B)
include a
local notation "U" => I.f.wide c P (r.d.pos ∩ P)
local notation "C" => I.f.turn c (r.d.pos ∩ P)
local notation "s" => r.shift I.f c P u B

theorem repr : Represents I s := by
  intro X sub
  have sub' : X ⊆ r.S ∪ I.f.real :=
    sub.trans (union_subset_union sdiff_subset (Subset.refl _))
  have old : (P ∩ (r.S ∪ I.f.real)) ∆ X ⊆ r.S ∪ I.f.real := by grind
  have eq := union_subset a.old.aux_live (old.trans (union_subset a.old.roots_live a.old.real_live))
  change Reg (s).A (I.f.aux r.d.pos ∪ X) ↔ _
  rw [a.reg_iff,a.xor_extra sub',reg_congr (A := u.A) (B := r.A)
    (fun _ hi _ hj => a.fixed _ (eq hi) _ (eq hj)),a.old.repr _ old]
  have e : r.used I.f ∆ ((P ∩ (r.S ∪ I.f.real)) ∆ X) = (s).used I.f ∆ X := by
    have := a.old.req
    have := a.old.good.frame.sep
    have := a.old.choice.1
    change ((I.f.req \ r.S) ∪ r.F) ∆ _ =
      ((I.f.req \ (r.S \ P)) ∪ (r.F ∆ (P ∩ I.f.real))) ∆ X
    rw [← symmDiff_assoc]; congr 1; grind
  rw [e]

theorem real_price (hi : i ∈ I.f.real) : (s).d.a i = change P r.d.a i := by
  have li := a.old.real_live hi
  change change U u.a (C i) = _
  rw [a.turn_plain (mem_union_right _ hi),change,change,a.price _ li]
  simp only [a.mir.wide_old (a.old.space li) a.bank]

theorem bud_price (hk : k ∈ r.d.pos) :
    (s).d.a k + (s).d.a (I.f.mate k) = r.d.q k := by
  have hb := r.d.pos_sub hk
  have bl := a.old.bud_live hb
  have tl := a.old.tip_live hb
  have wb := a.old.space bl
  have wt := a.old.space tl
  change change U u.a (C k) + change U u.a (C (I.f.mate k)) = _
  rw [a.mir.turn wb a.bank,a.mir.turn wt a.bank]
  by_cases hit : k ∈ P
  · have q := mem_inter.mpr ⟨hk,hit⟩
    have m : c k ∈ U := mem_union_right _ (mem_image_of_mem _ (I.f.aux_bud q))
    have n : c (I.f.mate k) ∈ U := mem_union_right _ (mem_image_of_mem _ (I.f.aux_tip q))
    rw [if_pos (I.f.aux_bud q),if_pos (I.f.aux_tip q),change,change,if_pos m,if_pos n]
    linarith only [a.clone k q]
  · have t : I.f.mate k ∉ P := mt (a.bud_iff hb).mpr hit
    have bk := a.old.lam.bank hb
    simp only [a.old.lam.ok.tip bk a.bank,a.old.lam.ok.bud bk a.bank,mem_inter,hit,
      and_false,ite_false,change,a.mir.wide_old wb a.bank,a.mir.wide_old wt a.bank,t,
      a.price _ bl,a.price _ tl]
    exact a.old.bal.bud k hb

theorem bal : Balanced I s := by
  refine ⟨?_,fun _ hk => a.bud_price hk⟩
  intro i hi
  have hm := a.old.lam.ok.paired.mem hi
  have both : i ∈ P ↔ I.f.mate i ∈ P := by
    have p : i ∈ I.f.core r.d.cuts := mem_union_left _ hi
    have q : I.f.mate i ∈ I.f.core r.d.cuts := mem_union_left _ hm
    exact ⟨fun h => a.mate h p,fun h => a.old.lam.ok.inv i ▸ a.mate h q⟩
  rw [a.real_price hi,a.real_price hm]
  have eq : ∀ x ∈ I.f.real, change (s).F I.c x = change P (change r.F I.c) x := by
    intro x hx
    change change (r.F ∆ (P ∩ I.f.real)) I.c x = _
    unfold change; split_ifs <;> grind
  rw [eq i hi,eq _ hm]
  by_cases t : i ∈ P
  · simp only [change,t,both.mp t,ite_true]
    simpa only [change] using (show -r.d.a i + -r.d.a (I.f.mate i) =
      -change r.F I.c i + -change r.F I.c (I.f.mate i) by
        linarith only [a.old.bal.pair i hi])
  · simpa only [change,t,mt both.mpr t,ite_false] using a.old.bal.pair i hi

theorem reals (h : V) : (s).d.reals I.f h = r.d.reals I.f h :=
  a.old.lam.reals_trim r.d.pos_sub _

theorem rich (hk : k ∈ r.d.pos) : Rich I.f (s).d k := by
  intro h hh
  obtain ⟨g,b⟩ := Dual.mem_below.mp hh
  obtain ⟨i,hi,n⟩ := (a.stock k (r.d.pos_sub hk)).1 _ (Dual.mem_below.mpr
    ⟨r.d.pos_sub g,(a.inside (a.aux_live (I.f.aux_bud g))).mp b⟩)
  exact ⟨i,(a.reals k).symm ▸ hi,mt (a.inside (a.real_live (Dual.mem_reals.mp hi).1)).mp n⟩

theorem raw : Raw I s :=
  ⟨a.old.good,sdiff_subset.trans a.old.req,a.old.toggle a.real,a.new_alt,a.lam,a.repr,a.bal,
    a.new_valid,fun _ hk => (Dual.mem_pos.mp hk).2,fun _ hk => a.rich hk⟩

theorem two_less : (s).S.card + 2 = r.S.card := by
  have q := card_sdiff_add_card_inter r.S P
  rw [inter_comm,a.two] at q
  exact q

end Shift

end LDMI
