import NR15.Root.Prepare

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


def laneAt (v : Seed F) (c : Bool) := Many.side (parcel v).1 c
def seen (v : Seed F) (c : Bool) := support (laneAt v c)
def level (v : Seed F) (c : Bool) := (laneAt v (!c)).1
def cloth (v : Seed F) := loom v (parcel v)
  (init (matrix v) (laneAt v true) (laneAt v false))
  (init (matrix v) (laneAt v false) (laneAt v true))

structure Stored (K : Matrix I I F) (h : I → I) (e : I → ℕ) (χ : I → Bool) (v : Seed F) : Prop where
  inj : Function.Injective e
  all : Stack.Lists (source v) (names e)
  color : ∀ i, shade v (e i) = χ i
  input : ∀ i j, matrix v (e i) (e j) = K j i
  index : ∀ i, up v (e i) = e (h i)

structure Promise (K : Matrix I I F) (h : I → I) (χ : I → Bool) : Prop where
  idem : ∀ i, h (h i) = h i
  skew : ∀ i j, K i j = -K j i
  white : ∀ i j, χ i = χ j → K i j = 0
  split : ∀ T (p : AllOrNone h T), ¬Single (owner p idem) →
    (∀ i, ¬Off (within T K) (owner p idem i)) → ∃ S, Proper (owner p idem) (within T K) S

variable {v : Seed F} (p : Stored K h e χ v)
include p

theorem Stored.len : (source v).1 = Fintype.card I := by
  rw [p.all.2,names,card_image_of_injective _ p.inj,card_univ]

theorem Stored.parts : Parts e (dark χ univ) (parcel v).1 :=
  Spine.parts p.all (fun i => by simp [p.color,dark])

theorem Stored.lists (c : Bool) : Stack.Lists (laneAt v c) (seen v c) := by
  cases c
  · exact ⟨rfl,p.parts.2.2.trans (congrArg card p.parts.2.1.symm)⟩
  exact ⟨rfl,p.parts.1.2.trans (congrArg card p.parts.1.1.symm)⟩

theorem Stored.black : (laneAt v true).1 = (dark χ univ).card :=
  p.parts.1.2.trans (card_image_of_injective _ p.inj)

theorem Stored.length (c : Bool) : (laneAt v c).1 ≤ Fintype.card I := by
  cases c
  · exact (p.parts.2.2.trans (card_image_of_injective _ p.inj)).trans_le (card_le_univ _)
  exact p.black.trans_le (card_le_univ _)

theorem Stored.scale : Scale χ (seen v) (level v) (cloth v) := by
  have a : weights (cloth v) = ((source v).1+1,(laneAt v true).1+1) := rfl
  refine ⟨by rw [a,p.len,p.black]; rfl,congrArg Nat.succ p.len,?_,?_,?_,?_⟩
  · rw [← (p.lists true).2,p.black]
    exact Nat.lt_succ_self _
  · rw [← (p.lists false).2]
    exact Nat.lt_succ_of_le (p.length false)
  · exact Nat.lt_succ_of_le (p.length false)
  exact Nat.lt_succ_of_le (p.black.le)

theorem Stored.owns (i : I) : e i ∈ seen v (χ i) := by
  cases c : χ i
  · rw [seen,show support (laneAt v false) = _ from p.parts.2.1]
    exact mem_image_of_mem _ (show i ∈ (dark χ univ)ᶜ by simp [dark,c])
  rw [seen,show support (laneAt v true) = _ from p.parts.1.1]
  exact mem_image_of_mem _ (show i ∈ dark χ univ by simp [dark,c])

theorem Stored.opposite (c : Bool) :
    target (cloth v) (univ.image e) c = seen v (!c) := by
  ext j
  constructor
  · intro m
    obtain ⟨w,q⟩ := mem_filter.mp m
    obtain ⟨i,t,rfl⟩ := mem_image.mp w
    change shade v (e i) ≠ c at q
    rw [p.color] at q
    have b : χ i = !c := by cases c <;> cases g : χ i <;> simp_all
    exact b ▸ p.owns i
  intro m
  cases c
  · rw [show seen v (!false) = _ from p.parts.1.1] at m
    obtain ⟨i,w,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨named _ _,show shade v (e i) ≠ false by
      rw [p.color,(mem_filter.mp w).2]; decide⟩
  rw [show seen v (!true) = _ from p.parts.2.1] at m
  obtain ⟨i,w,rfl⟩ := mem_image.mp m
  exact mem_filter.mpr ⟨named _ _,show shade v (e i) ≠ true by
    rw [p.color]; exact fun d => mem_compl.mp w (mem_filter.mpr ⟨mem_univ _,d⟩)⟩

end NR15.Root.DNS.Spine

