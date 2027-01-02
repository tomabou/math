import NR15.Root.Map

/-! Dense initial components and their compiled materialization. -/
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

  {x : Surface F} {δ : I → Finset I}

def mark (x : Surface F) (a i : ℕ) := decide (2*a < degree x i)
def record (x : Surface F) (a i : ℕ) : Cell :=
  if mark x a i then (true,i+1,near x i) else
    (true,0,Stack.cat (heap x i) (near x i))
def pad : Cell := (false,0,Stack.zero)

def records (x : Surface F) (a : ℕ) :=
  Stack.spread (listAll x) (fun _ => pad) (record x a)
def dense (x : Surface F) (a : ℕ) : Desk := (Forest.zero,records x a)
def trial (K : Matrix I I F) (L : I → H) (χ : I → Bool) (x : Surface F) (a : ℕ) :=
  denseTrial K L (weight x χ) a

theorem Prepared.start (p : Prepared K L e χ U k x δ) (a : ℕ) :
    Desk.Valid (trial K L χ x a) δ e (dense x a) id := by
  refine ⟨p.inj,Forest.initial _,?_⟩
  rintro _ ⟨m,_⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp m
  have q : fib e id (e i) = {i} := by ext; simp [p.inj.eq_iff]
  rw [q]
  change Cell.Good _ _ _ _ (records x a (e i))
  rw [records,Stack.spread_on (p.present _),record,mark,p.degree]
  split
  next y => exact Cell.start p.star (p.corners i) (show 2*a < deg K (weight x χ) i by simpa using y)
  next y =>
    exact Cell.dark p.star (p.corners i) (fun h => y (decide_eq_true (show 2*a < deg K (weight x χ) i from h))) (p.hood i).1

abbrev DenseItem (F : Type) := (Surface F × ℕ) × ℕ

def Tile : Row (DenseItem F) Cell := fun z y t =>
  1 ≤ t ∧ ((near z.1.1 z.2).1:ℝ) ≤ t ∧ y = record z.1.1 z.1.2 z.2

def Fields : Row (Surface F × ℕ) (Mem Cell) :=
  MapOn (fun x => listAll x.1) (fun _ _ => pad) Tile

theorem pay_tile : Bill F (Tile (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  let f := fun z : DenseItem F => (heap z.1.1 z.2,near z.1.1 z.2)
  let c := fun i => Stack.cat (f (a i)).1 (f (a i)).2
  have u : Budget T := fun i => (h i).1
  have q := ((show Fixed F f by unfold f; circuit).paid a u).seq
    (Stack.bill.paid (b:=c) fun i => ⟨rfl,(h i).1,(h i).2.1⟩)
  let g := fun z : DenseItem F × Stack =>
    if mark z.1.1.1 z.1.1.2 z.1.2 then (true,z.1.2+1,near z.1.1.1 z.1.2)
    else (true,0,z.2)
  exact ((Paid.input.pair q).thenFixed (show Fixed F g by unfold g; circuit) u).congr
    fun i => (h i).2.2.symm

theorem pay_fields : Bill F (Fields (F:=F)) :=
  pay_map (by circuit) (by circuit) pay_tile

theorem Prepared.size_eq (p : Prepared K L e χ U k x δ) :
    (listAll x).1 = Fintype.card I := by
  rw [p.all.2,names,card_image_of_injective _ p.inj,card_univ]

theorem Prepared.fields (p : Prepared K L e χ U k x δ) (a : ℕ) :
    Fields (x,a) (records x a) (1+3*(listAll x).1) := by
  let c := fun i => 1+((near x i).1:ℝ)
  refine mapOn (x:=(x,a)) (p:=Tile) (l:=fun z => listAll z.1) (s:=fun _ _ => pad)
    (f:=record x a) (c:=c) p.all p.inj (by simp) ?_ ?_
  · have q := p.sparse
    have s : (∑ i, ((near x (e i)).1:ℝ)) ≤ 2*(listAll x).1 := by exact_mod_cast q
    simp [c,sum_add_distrib,← p.size_eq]
    linarith
  intro i
  have g : 1 ≤ c (e i) := by simp [c]
  exact ⟨g,g,le_add_of_nonneg_left zero_le_one,rfl⟩

end NR15.Root.DNS.Chain
