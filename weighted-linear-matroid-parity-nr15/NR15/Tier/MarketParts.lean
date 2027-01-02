import NR15.Tier.Market

/-! Proof that the numerical blocks slice exactly the physical classes. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Market
open NR53 NR53.Phys NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Deal
open NR15.Tier.Wire.Reader (Image run cabinet)
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ} {A : NR53.Mat F r p} {J : Selection p}
  {S : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}


abbrev pivot (k : Pillar R f) := R.hub k.val
abbrev key (k : Pillar R f) := (pivot k).val
abbrev lot (p : ℕ) (d : Book F) (k : Pillar R f) := hand p d (key k)

theorem key_inj : Function.Injective (key (R:=R) (f:=f)) := by
  intro i j e
  have b : R.hub i.val = R.hub j.val := Fin.ext e
  apply Subtype.ext
  simpa only [R.own] using congrArg R.ofAxis b

namespace Correct
variable {d : Book F} {q : Branched.Source A w J S τ C s z} (a : Correct d q)
  (c : Branched.Chart A w J S L z R P f m g) (k : Pillar R f)
include a c

theorem hits (i : Fin p) :
    i ∈ Set.range (put p d (key k)) ↔ position q c i = k := by
  refine ((Gather.valid p (mark d) d.1 (key k)).onto i).trans ?_
  rw [a.owner c]
  exact key_inj.eq_iff

theorem cells (j : Fin n) :
    j ∈ Set.range (link τ d (key k)) ↔ R.ofAxis j = k.val := by
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    exact (a.primary c _ _).trans (congrArg Subtype.val ((a.hits c k _).mp ⟨i,rfl⟩))
  intro e
  obtain ⟨⟨i,b⟩,rfl⟩ := (q.real_part c j).mpr (e.symm ▸ k.property)
  obtain ⟨v,rfl⟩ := (a.hits c k i).mpr (Subtype.ext ((a.primary c i b).symm.trans e))
  exact ⟨(v,b),rfl⟩

theorem parcel : Parcel (lot p d k) τ k (position q c) (pairFee J w)
    (link τ d (key k)) (put p d (key k)) :=
  ⟨a.hits c k,a.cells c k,fun _ => rfl,a.toll (key k)⟩

theorem site : Site (lot p d k) (cabinet z) (Recording.label τ) (pivot k) (link τ d (key k)) := by
  have home : currentPin n (cabinet z) = Wedge.home R :=
    (Phys.printed (z:=start z 0) c.stack.root.data).1
  refine ⟨.all a.file,rfl,?_,?_,addressed d (key k) a.names,?_,label_iff d (key k),?_⟩
  · rw [home,Wedge.home,pivot,R.own]
  · intro i
    rw [home,a.cells c k]
    exact ⟨congrArg R.hub,fun t => by simpa only [Wedge.home,pivot,R.own] using congrArg R.ofAxis t⟩
  · intro i
    change Front.paint n (start z 0).1.1 ((layout τ).leg (put p d (key k) i.1,i.2)) = _
    rw [q.filed.trace.paint,a.signs]
    simp only [basisSide,a.side]
  intro i
  let j := put p d (key k) i
  have b : Sum.inl j ∈ realPairs p S :=
    mem_image_of_mem (Sum.inl : Fin p → Ordinary.Name p S) (mem_univ j)
  rw [← Wire.Reader.leaves (x:=start z 0) q.filed.length]
  exact (q.filed.trace.fee _ b).trans ((q.signed j).trans (a.toll (key k) i))

theorem nonempty : 0 < pairs (lot p d k) := by
  obtain ⟨i,_⟩ := (a.cells c k (pivot k)).mpr (R.own _)
  exact Nat.zero_lt_of_lt i.1.isLt

theorem real (i : Fin n) : 0 < pairs (hand p d i.val) ↔ ∃ k : Pillar R f, pivot k = i := by
  constructor
  · intro e
    let j := put p d i.val ⟨0,e⟩
    refine ⟨position q c j,Fin.ext ?_⟩
    exact (a.owner c j).symm.trans ((Gather.valid p (mark d) d.1 i.val).owner ⟨0,e⟩)
  rintro ⟨k,rfl⟩
  exact a.nonempty c k

end Correct
end NR15.Tier.Market
