import NR15.Root.Stitch

/-! Physical adjacency package for a low-degree trial. -/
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

def neighbors : Row (Surface F × ℕ) Stack := fun z => Stack.Cat (heap z.1 z.2,near z.1 z.2)
def mergeLists : Row (Surface F) (Mem Stack) :=
  MapOn listAll (fun _ _ => Stack.zero) neighbors

theorem pay_merge : Bill F (mergeLists (F:=F)) := by
  refine pay_map (by circuit) (by circuit) ?_
  exact pay_once Stack.bill (fun z => (heap z.1 z.2,near z.1 z.2)) (by circuit)
    fun h => ⟨h.2.1,h⟩

theorem Prepared.merged (p : Prepared K L e χ U k x δ) :
    mergeLists x (joined x) (1+3*(listAll x).1) := by
  let c := fun i => 1+((near x i).1:ℝ)
  refine mapOn (x:=x) (p:=neighbors) (l:=listAll) (s:=fun _ _ => Stack.zero)
    (f:=both x) (c:=c) p.all p.inj (by simp) ?_ ?_
  · have q := p.sparse
    have s : (∑ i, ((near x (e i)).1:ℝ)) ≤ 2*(listAll x).1 := by exact_mod_cast q
    simp [c,sum_add_distrib,← p.size_eq]
    linarith
  intro i
  have g : 1 ≤ c (e i) := by simp [c]
  exact ⟨g,rfl,g,le_add_of_nonneg_left zero_le_one⟩

def Pack : Row (Surface F × ℕ) (Layers.Command F) := fun z w t =>
  1 ≤ t ∧ ((listAll z.1).1:ℝ) ≤ t ∧
  mergeLists z.1 (joined z.1) t ∧
  w = ((stencil z.1,(listAll z.1).1),low z.1 z.2)

theorem pay_pack : Bill F (Pack (F:=F)) := by
  apply Bill.uniform
  intro J a b T h
  have t : Budget T := fun i => (h i).1
  have p := Paid.input (F:=F) (a:=a) (T:=T)
  have l := p.fst.seq (pay_merge.paid (b:=fun i => joined (a i).1) (fun i => (h i).2.2.1))
  let u := fun z : Surface F × ℕ => listAll z.1
  have f : Fixed F u := by unfold u; circuit
  have w : ∀ i, ((u (a i)).1:ℝ) ≤ T i := fun i => (h i).2.1
  have r := Stack.pay_spread (F:=F) (g:=fun z => heap z.1.1 z.2) (l:=u)
    (by circuit) f (b:=fun _ _ => Stack.zero) (by circuit) t w
  have g := Stack.paid_take (F:=F) a (p:=fun z => chooseLow z.1.1 z.1.2 z.2)
    f (by circuit) t w
  let make := fun z : (Surface F × ℕ) × (Mem Stack × Mem Stack) × Stack =>
    let s := z.1.1
    let v : Layers.Stencil F := (((grid s,z.2.1.1),near s),z.2.1.2,col s,cap s)
    ((v,(listAll s).1),if z.2.2.1 = (listAll s).1 then z.2.2.pop else z.2.2)
  exact ((p.pair ((r.pair l).pair g)).thenFixed
    (show Fixed F make by unfold make; circuit) t).congr (fun i => (h i).2.2.2.symm)

theorem Prepared.pack (p : Prepared K L e χ U k x δ) (a : ℕ) :
    Pack (x,a) (Layers.env (stencil x) e,Chain.low x a) (1+3*(listAll x).1) :=
  ⟨by simp,by dsimp; linarith [(Nat.cast_nonneg (α:=ℝ) (listAll x).1)],
    p.merged,by simp [Layers.env,p.all.2]⟩

end NR15.Root.DNS.Chain
