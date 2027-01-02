import NR15.Root.Surface

/-! Turning the chain tables into a dense trial and a DFS oracle. -/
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

def blocks (x : Surface F) : Sides (Block F) :=
  ((atlas (lane x true)).1,(atlas (lane x false)).1)
def frame (x : Surface F) (a : ℕ) : View F :=
  ((grid x,col x),(Stack.spread (listAll x) (fun _ => Stack.zero) (covered x a),
    Stack.spread (listAll x) (fun _ => 0) (same x)),blocks x,cap x)

theorem frame_block (x : Surface F) (a : ℕ) (c : Bool) :
    block (frame x a) c = (atlas (lane x c)).1 := by cases c <;> rfl

theorem frame_size (x : Surface F) (a : ℕ) (c : Bool) :
    size (frame x a) c = count (lane x c) := by rw [size,frame_block]; rfl

theorem Prepared.present (p : Prepared K L e χ U k x δ) (i : I) :
    e i ∈ support (listAll x) := p.all.1.symm ▸ named _ _

theorem Prepared.setup (p : Prepared K L e χ U k x δ) (a : ℕ) :
    Many.Setup K e χ (weight x χ) a (cap x) (frame x a) (bounds x a) U (slices x) := by
  refine ⟨p.white,p.matrix,p.color,?_,?_,?_,rfl,p.member,p.width,?_,?_,?_,?_⟩
  · intro i
    simp only [frame,Stack.spread_on (p.present _),same,p.color,weight]
  · intro i h
    simp only [frame,Stack.spread_on (p.present _)]
    exact p.sample h
  · intro i j g
    simp only [frame,Stack.spread_on (p.present _),covered,Stack.front,bounds,
      Nat.add_sub_cancel,opposite,p.color,g,le_refl]
  · intro c
    rw [frame_block]
    exact (p.valid c).loaded.proper.valid
  · intro c v m
    rw [frame_size] at m
    rw [frame_block,← (p.valid c).names.1]
    exact (p.valid c).loaded.norm m
  · exact fun c => (p.valid c).loaded.root
  intro c
  rw [frame_size,(p.valid c).height]
  exact (p.valid c).depth

theorem bank_frame (a : ℕ) :
    ValidBank (frame x a) U (slices x) d r ↔ banks x U d r := by
  unfold banks ValidBank cache
  simp only [frame_size]
  rfl

theorem Prepared.balance (p : Prepared K L e χ U k x δ) (a : ℕ) :
    balance U (frame x a) r =
      4*cells (U true) (k true+1) (r true) + 4*cells (U false) (k false+1) (r false) := by
  rw [Many.balance,frame_size,frame_size,(p.valid _).height,(p.valid _).height]

def Frame : Row (Surface F × ℕ) (View F) := fun x y t =>
  1 ≤ t ∧ ((listAll x.1).1:ℝ) ≤ t ∧ y = frame x.1 x.2

theorem pay_frame : Bill F (Frame (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  have u : Budget T := fun i => (h i).1
  let l := fun z : Surface F × ℕ => listAll z.1
  have g : Fixed F l := by unfold l; circuit
  let c := fun z : (Surface F × ℕ) × ℕ => covered z.1.1 z.1.2 z.2
  let m := fun z : (Surface F × ℕ) × ℕ => same z.1.1 z.2
  have w : ∀ i, ((l (a i)).1:ℝ) ≤ T i := fun i => (h i).2.1
  have g₁ := Stack.pay_spread (g:=c) (by unfold c; circuit) g (b:=fun _ _ => Stack.zero)
    (by circuit) u w
  have g₂ := Stack.pay_spread (g:=m) (by unfold m; circuit) g (b:=fun _ _ => 0)
    (by circuit) u w
  let f := fun z : (Surface F × ℕ) × Mem Stack × Mem ℕ =>
    ((grid z.1.1,col z.1.1),z.2,blocks z.1.1,cap z.1.1)
  exact ((Paid.input.pair (g₁.pair g₂)).thenFixed
    (show Fixed F f by unfold f; circuit) u).congr (fun i => (h i).2.2.symm)

end NR15.Root.DNS.Chain
