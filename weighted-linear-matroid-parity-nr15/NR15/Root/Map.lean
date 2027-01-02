import NR15.Root.Plane

/-! Materializing variable-cost records on sparse global names. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run Finset RangeCheck
variable {F I X Y : Type} [Field F] [DecidableEq F] [Fintype I]
  {x : X} {y : Y} {t : ℝ} {i j : ℕ} {e : I → ℕ} {l : Stack}
  {S : Finset ℕ}

theorem Stack.Lists.sum {M : Type} [AddCommMonoid M] (u : Stack.Lists l S) (f : ℕ → M) :
    (∑ i ∈ range l.1, f (l.2 i)) = ∑ i ∈ S, f i := by
  rw [← u.1,support,sum_image u.inj]

theorem Stack.Lists.sum_names {M : Type} [AddCommMonoid M]
    (u : Stack.Lists l (names e)) (p : Function.Injective e) (f : ℕ → M) :
    (∑ i ∈ range l.1, f (l.2 i)) = ∑ i, f (e i) := by
  rw [u.sum,names,sum_image p.injOn]

def MapStep (l : X → Stack) (p : Row (X × ℕ) Y) : Row ((X × ℕ) × Mem Y) (Mem Y) :=
  fun z y t => 1 ≤ t ∧ ∃ v, p (z.1.1,(l z.1.1).2 z.1.2) v t ∧
    y = store z.2 ((l z.1.1).2 z.1.2) v

def MapOn (l : X → Stack) (s : X → Mem Y) (p : Row (X × ℕ) Y) :=
  Pass (fun x => (l x).1) s (MapStep l p)

theorem pay_map {l : X → Stack} {s : X → Mem Y} {p : Row (X × ℕ) Y}
    (h : Fixed F l) (u : Fixed F s) (a : Bill F p) : Bill F (MapOn l s p) := by
  refine pay_pass h.fst u ?_
  apply Bill.uniform
  intro I x y t g
  choose v b q using fun i => (g i).2
  have f := Fixed.var (F:=F) (X:=(X × ℕ) × Mem Y)
  have r := (f.fst.fst.seq h).snd.get f.fst.snd
  have d : Budget t := fun i => (g i).1
  have w := ((f.fst.fst.pair r).paid x d).seq (a.paid b)
  have z := ((f.snd.pair r).paid x d).pair w
  exact (z.thenFixed (show Fixed F
    (fun t : (Mem Y × ℕ) × Y => store t.1.1 t.1.2 t.2) by circuit) d).congr
      (fun i => (q i).symm)

theorem mapOn {l : X → Stack} {s : X → Mem Y} {p : Row (X × ℕ) Y}
    {f : ℕ → Y} {c : ℕ → ℝ} (a : Stack.Lists (l x) (names e))
    (h : Function.Injective e) (r : 1 ≤ t) (b : ∑ i, c (e i) ≤ t)
    (g : ∀ i, 1 ≤ c (e i) ∧ p (x,e i) (f (e i)) (c (e i))) :
    MapOn l s p x (Stack.spread (l x) (s x) f) t := by
  refine ⟨r,Stack.fill (l x) (s x) f,fun i => c ((l x).2 i),rfl,rfl,?_,?_⟩
  · intro i m
    obtain ⟨k,_,u⟩ := mem_image.mp (a.get m)
    have d : 1 ≤ c ((l x).2 i) ∧ p (x,(l x).2 i) (f ((l x).2 i)) (c ((l x).2 i)) :=
      u ▸ g k
    exact ⟨d.1,d.1,_,d.2,rfl⟩
  rwa [a.sum_names h]

end NR15.Root.DNS
