import NR15.Root.Sample

/-! Interface between current semantic axes and a pair of persistent
chain tables. All row labels are global and may be sparse. -/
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

abbrev Surface (F : Type) :=
  ((Grid F × Mem Bool) × Sides (Chunk F)) × (Stack × Mem Stack) × Sides ℕ × ℕ
def grid (x : Surface F) := x.1.1.1
def col (x : Surface F) := x.1.1.2
def chunks (x : Surface F) := x.1.2
def listAll (x : Surface F) := x.2.1.1
def near (x : Surface F) := x.2.1.2
def weights (x : Surface F) := x.2.2.1
def cap (x : Surface F) := x.2.2.2
def lane (x : Surface F) (c : Bool) := side (chunks x) c
def opposite (x : Surface F) (i : ℕ) := side (weights x) (!(col x i))
def same (x : Surface F) (i : ℕ) := side (weights x) (col x i)
def weight (x : Surface F) (χ : I → Bool) (i : I) := side (weights x) (χ i)
def heap (x : Surface F) (i : ℕ) := ((lane x (col x i)).2 i).1
def degree (x : Surface F) (i : ℕ) := (heap x i).1 * opposite x i
def covered (x : Surface F) (a i : ℕ) := (heap x i).front (take a (opposite x i))
def bounds (x : Surface F) (a j : ℕ) := take a (opposite x (j-1))
def banks (x : Surface F) (U : Bool → Finset ℕ) (d : Sides Bank) (r : Bool → Index) :=
  ∀ c, cache (grid x) (U c) (lane x c) (side d c) (r c)
def slices (x : Surface F) (c : Bool) := labels (lane x c)

structure Prepared (K : Matrix I I F) (L : I → H) (e : I → ℕ) (χ : I → Bool)
    (U : Bool → Finset ℕ) (k : Bool → ℕ) (x : Surface F) (links : I → Finset I) : Prop where
  inj : Function.Injective e
  white : ∀ i j, χ i = χ j → K i j = 0
  matrix : ∀ i j, grid x (e i) (e j) = K j i
  color : ∀ i, col x (e i) = χ i
  valid : ∀ c, Good (grid x) (U c) ((live χ c).image e) (cap x) (k c) (lane x c)
  member : ∀ i, e i ∈ U (χ i)
  width : ∀ c, (U c).card ≤ cap x
  size : (names e).card ≤ cap x
  all : Stack.Lists (listAll x) (names e)
  positive : ∀ c, 0 < side (weights x) c
  star : Links L links
  corners : ∀ i, Stack.Names e (near x (e i)) (links i)
  sparse : ∑ i, (near x (e i)).1 ≤ 2*(listAll x).1

variable {x : Surface F} {a' : I → Finset I}

theorem Prepared.opp (p : Prepared K L e χ U k x a') (g : χ j ≠ χ i) :
    weight x χ j = opposite x (e i) := by
  rw [opposite,p.color]
  have t : χ j = !χ i := by cases a : χ j <;> cases b : χ i <;> simp_all
  exact congrArg (side (weights x)) t

theorem Prepared.hood (p : Prepared K L e χ U k x a') (i : I) :
    Stack.Lists (heap x (e i)) ((hits K i).image e) := by
  have h := (p.valid (χ i)).names.1
  have h₁ := (p.valid (χ i)).adj (e i) (h.symm ▸ p.member i)
  have g : neigh (grid x) (e i) ((live χ (χ i)).image e) = (hits K i).image e := by
    ext j
    constructor
    · intro m
      obtain ⟨c,b⟩ := mem_filter.mp m
      obtain ⟨q,y,rfl⟩ := mem_image.mp c
      rw [p.matrix] at b
      exact mem_image_of_mem _ (mem_hits.mpr b)
    intro m
    obtain ⟨q,y,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_image_of_mem _ (hit_live p.white y),by rw [p.matrix]; exact mem_hits.mp y⟩
  rw [g] at h₁
  rw [heap,p.color]
  exact h₁.lists

theorem Prepared.degree (p : Prepared K L e χ U k x a') (i : I) :
    degree x (e i) = deg K (weight x χ) i := by
  rw [Chain.degree,(p.hood i).2,card_image_of_injective _ p.inj,deg,
    mass_mono_color (fun _ => p.opp) (hit_live p.white)]

theorem Prepared.sample (p : Prepared K L e χ U k x a') (h : 2*a < deg K (weight x χ) i) :
    Enough K e χ (weight x χ) a i (covered x a (e i)) :=
  enough (p.hood i) p.white p.inj (fun _ => p.opp) (p.positive _) h

end NR15.Root.DNS.Chain
