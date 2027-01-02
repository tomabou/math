import NR15.Flag.CoastAll
import NR15.Flag.CoastWake
/-! An affected wide cell contains a real flipped pair. In
particular no singleton deletion is counted as a marked visit. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover NR53.Branched
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs NR15.Root.Tags NR15.Tier.Tree
open NR15.Root
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {r p h n : ℕ}
  {A : Mat F r p} {J K : Selection p} {S T : Selection r} {w : Fin p → ℤ} {L : Prices r h}
  {U H : Type} [Fintype U] {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {g : ↥S → Fin n} {z : Depot F}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
  {Q : H → Tagged F (Fin n) (Fin p)}
  [DecidableEq H] [Fintype (Pillar R f)]
  (q : Source A w J S τ C s z)
  (c : Branched.Chart A w J S L z R P f m g)
  (unique : NoNeutral A w L J S)


open scoped symmDiff
open NR15.Flag.Pf.Tag.Setting

variable {B : Selection p} {X : Selection r} (t : Registered q c Q)
    (v : Tight A w L J S (J ∆ B) X)


open NR53.Phys.Bands Retire


open NR53.Phys.Bands Retire
open NR53.Packing
variable {Y : Publication F n (Fin p)} {x : Cabinet F} {pay : Fin p → ℤ}
    {i j : Fin n} {d : ℕ}
    (st : Begins x C τ (Sum.inl : Fin p → Ordinary.Name p S) pay s Y 0)
    (gs : Growing n x 0) (b : IndexStack.wide j (Level.cell x d j))

local notation "lab₀" => (Sum.inl : Fin p → Ordinary.Name p S)
include st gs b

theorem real_cell (u : i ∈ Level.cell x d j) :
    ∃ l : Fin p, ∃ c, i = (layout τ).leg (l,c) ∧ τ.fst (.inl l) ∈ Level.cell x d j := by
  have a := gs _ (Nat.zero_le _) _ b
  obtain ⟨U,H,hU,D,R,p,h,P,T,z,q,t⟩ := st d (Nat.zero_le _) ⟨_,a⟩
  have k := t.slice.identifies u
  have a₁ : d < Level.depth x (R.hub (R.ofAxis i)).val := by rwa [k]
  have y := t.member a₁ (by rwa [k])
  obtain ⟨l,e⟩ := t.data.real i y
  obtain ⟨_,r⟩ := t.data.visible
  have w : R.ofAxis (τ.fst (.inl l)) = R.ofAxis i :=
    (home_iff _ _ _).mp (r.covers _ _ (congrArg τ.snd ((τ.left _).trans e.symm)))
  have h : τ.fst (.inl l) ∈ Level.cell x d j := by
    rw [← k]
    exact (t.slice.agrees a₁.le).mpr w
  rcases τ.pairs _ e with e|e
  · exact ⟨l,false,e,h⟩
  exact ⟨l,true,e,h⟩

theorem disjoint_hit (h : ¬ (portion x τ lab₀ B d j).Nonempty) :
    Disjoint (Level.cell x d j) ((layout τ).domain B X) := by
  refine Set.disjoint_left.mpr ?_
  intro i u v
  obtain ⟨l,c,rfl,m⟩ := real_cell st gs b u
  rcases List.mem_append.mp v with t|t
  · obtain ⟨m₀,f,e,w⟩ := (layout τ).real.mp t
    have e : l = m₀ := congrArg Prod.fst ((layout τ).pair w)
    exact h ⟨l,mem_filter.mpr ⟨e.symm ▸ f,m⟩⟩
  obtain ⟨k,_,h⟩ := (layout τ).single.mp t
  exact (layout τ).apart _ _ h.symm

end NR15.Flag.Ordered

