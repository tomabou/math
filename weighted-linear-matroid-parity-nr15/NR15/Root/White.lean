import NR15.Root.ProductCharge

/-! A white-only star test needs one proportionality comparison
per arm. It uses the same bank as the threshold trials. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}

def blackSet (χ : I → Bool) := (Many.live χ false)
def whiteTable (x : Surface F) := (atlas (lane x false)).1
def first (x : Surface F) := (whiteTable x).2 1
def light (x : Surface F) (i : ℕ) := decide (first x i ≠ 0)

def Related (K : Matrix I I F) (χ : I → Bool) (i j : I) :=
  χ i = false ∧ χ j = false ∧ ∃ q : F, ∀ y, K y j = q*K y i
def Off (K : Matrix I I F) (i : I) := ∀ j, K j i = 0

theorem width (p : Prepared K L e χ U k x δ) : count (lane x false) = k false + 1 :=
  (p.valid _).height

theorem dim (p : Prepared K L e χ U k x δ) :
    RangeCheck.Norm (Chain.grid x) (U false) ((blackSet χ).image e) (first x) := by
  have v := (p.valid false).loaded
  have q := v.norm v.proper.valid.root
  rw [(p.valid false).names.1,v.root] at q
  exact q

theorem off_iff (p : Prepared K L e χ U k x δ) (a : χ i = false) :
    first x (e i) = 0 ↔ Off K i := by
  rw [(dim p).1 _ (a ▸ p.member i)]
  constructor
  · intro g j
    by_cases m : χ j = false
    · exact p.white _ _ (m.trans a.symm)
    rw [← p.matrix]
    exact g _ (mem_image_of_mem e (mem_filter.mpr ⟨mem_univ j,m⟩))
  intro g j t
  obtain ⟨y,_,rfl⟩ := mem_image.mp t
  rw [p.matrix,g y]

theorem zero_iff (p : Prepared K L e χ U k x δ) :
    (heap x (e i)).1 = 0 ↔ Off K i := by
  rw [(p.hood i).2,card_image_of_injective _ p.inj,card_eq_zero]
  simp [Off,hits,eq_empty_iff_forall_notMem]

def ratio (x : Surface F) (i j : ℕ) := first x j / first x i
def job (x : Surface F) (i j : ℕ) : Job F :=
  (whiteTable x,(i,j,ratio x i j),1,Chain.cap x)

theorem relation (p : Prepared K L e χ U k x δ) (a : χ i = false) (b : χ j = false)
    (m : first x (e i) ≠ 0) (n : first x (e j) ≠ 0) :
    Related K χ i j ↔
      EqOn (Chain.grid x) ((blackSet χ).image e) (e i) (e j) (ratio x (e i) (e j)) := by
  have h : e i ∈ U false := a ▸ p.member i
  have g : e j ∈ U false := b ▸ p.member j
  constructor
  · rintro ⟨_,_,c,t⟩
    have y : c ≠ 0 := by
      rintro rfl
      exact n ((off_iff p b).mpr fun k => by rw [t,zero_mul])
    have q : EqOn (Chain.grid x) ((blackSet χ).image e) (e i) (e j) c := by
      rintro _ v
      obtain ⟨u,_,rfl⟩ := mem_image.mp v
      rw [p.matrix,p.matrix,t]
    rwa [ratio,(div_eq_iff m).mpr ((dim p).2 _ h _ g _ y q)]
  intro t
  refine ⟨a,b,ratio x (e i) (e j),fun y => ?_⟩
  by_cases w : χ y = false
  · rw [p.white _ _ (w.trans a.symm),p.white _ _ (w.trans b.symm),mul_zero]
  have v := t _ (mem_image_of_mem e (mem_filter.mpr ⟨mem_univ y,w⟩))
  rwa [p.matrix,p.matrix] at v

end NR15.Root.DNS.Spine
