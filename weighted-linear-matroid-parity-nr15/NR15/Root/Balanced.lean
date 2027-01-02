import NR15.Root.ProgressSplit

/-! The public balanced split returns an actual Boolean mask. -/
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

abbrev Mask := Mem Bool
abbrev Read := (Stack × ℕ) × Layers.Pick
def Key : Row (Read × ℕ) Bool := fun x y t =>
  1 ≤ t ∧ ∃ j, Forest.Lookup ((x.1.2.2.2.1,x.2),x.1.1.2) j t ∧
    y = Layers.selected x.1.2 x.2 j
def Mark : Row Read Mask := MapOn (fun x => x.1.1) (fun _ _ => false) Key

theorem pay_mark : Bill F Mark := by
  refine pay_map (by circuit) (by circuit) ?_
  apply Bill.uniform
  intro I a b T h
  choose j m q using fun i => (h i).2
  have t : Budget T := fun i => (h i).1
  let f := fun v : Read × ℕ => ((v.1.2.2.2.1,v.2),v.1.1.2)
  have y := ((show Fixed F f by unfold f; circuit).paid a t).seq (Forest.paid_lookup.paid m)
  let g := fun z : (Read × ℕ) × ℕ => Layers.selected z.1.1.2 z.1.2 z.2
  exact ((Paid.input.pair y).thenFixed (show Fixed F g by unfold g; circuit) t).congr
    fun i => (q i).symm

theorem Prepared.mark (p : Prepared K L e χ U k x δ) {z : Layers.Pick}
    (g : reports K L e S z) :
    ∃ m, Mark ((listAll x,cap x),z) m (Engine.time (cap x) ((listAll x).1+1)) ∧
      Layers.Flag e S m := by
  obtain ⟨_,_,r,d,h⟩ := g
  let m := Stack.spread (listAll x) (fun _ => false) (Layers.hit z r)
  refine ⟨m,?_,fun i => by rw [show m (e i) = Layers.hit z r (e i) from
    Stack.spread_on (p.present _)]; exact h i⟩
  refine mapOn (p:=Key) (x:=((listAll x,cap x),z)) (l:=fun x => x.1.1)
    (s:=fun _ _ => false) (f:=Layers.hit z r) (c:=fun _ => (ticks (cap x):ℝ))
    p.all p.inj (Engine.time_pos _ (Nat.succ_pos _)) ?_ ?_
  · simp [Engine.time,← p.size_eq]
    nlinarith [Nat.cast_nonneg (α:=ℝ) (ticks (cap x))]
  intro i
  have y : (1:ℝ) ≤ ticks (cap x) := by exact_mod_cast Nat.succ_pos _
  exact ⟨y,y,_,⟨_,_,d,named e i,rfl,p.size,by simp [ticks]⟩,rfl⟩

abbrev Request (F : Type) := Surface F × Sides Bank
def begin (z : Request F) :=
  (cursor z.1 (base z.1) z.2,cap z.1*base z.1+1)
def Balanced : Row (Request F) (Sides Bank × Mask) := fun v y t =>
  1 ≤ t ∧ ∃ z b, Stopped seek again (begin v) z b ∧ b ≤ t ∧
    y.1 = z.1.2 ∧ ∃ c, Mark ((listAll v.1,cap v.1),z.2) y.2 c ∧ c ≤ t

theorem pay_balanced : Bill F (Balanced (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  choose z g y q u c v w using fun i => (h i).2
  have t : Budget T := fun i => (h i).1
  have r := ((show Fixed F (begin (F:=F)) by circuit).paid a t).seq ((pay_seek.paid y).mono q)
  let f := fun z : Request F × Cursor F => ((listAll z.1.1,cap z.1.1),z.2.2)
  have l := ((Paid.input.pair r).thenFixed
    (show Fixed F f by unfold f; circuit) t).seq ((pay_mark.paid (b:=fun i => (b i).2) v).mono w)
  exact (r.fst.snd.pair l).congr (fun i => Prod.ext (u i).symm rfl)

end NR15.Root.DNS.Chain
