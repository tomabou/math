import NR15.Tier.OASpend
/-! Every listed coordinate pays according to its own query colour. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ t : ℝ} {a : Input F} {z : Output} {M : Mem Route}

def Query : Row (Post F × ℕ) Route :=
  fun x y t => Cost (fetch x.1.1.1 x.1.2.1 x.2) t ∧ y = answer x.1 x.2
def Posting : Row (Post F) (Mem Route) :=
  MapOn targets (fun x => x.2.2.2) Query

theorem pay_query : Bill F (Query (F:=F)) := by
  apply Bill.uniform
  intro J x y t h
  have u : Budget t := fun i => (h i).1.1
  let f := fun z : Post F × ℕ => fetch z.1.1.1 z.1.2.1 z.2
  have p := ((show Fixed F f by unfold f; circuit).paid x u).seq
    (pay_run (fun i => (h i).1))
  let d := fun z : (Post F × ℕ) × Index => if z.2.1 then
      (true,z.1.1.2.2.1.2 (z.1.1.2.2.1.1-1-z.2.2)) else z.1.1.2.2.2 z.1.2
  exact ((Paid.input.pair p).thenFixed (show Fixed F d by unfold d; circuit) u).congr
    (fun i => (h i).2.symm)

theorem pay_post : Bill F (Posting (F:=F)) :=
  pay_map (by unfold targets; circuit) (by circuit) pay_query

def tariff (n b : ℕ) (Z₀ : ℝ) (u : Bool) : ℝ := if u then n*Z₀ else b*Z₀

theorem sum_tariff (p : Covers χ S Z₀ t) (D : Finset I) :
    ∑ i ∈ D, tariff #S #(dark χ S) Z₀ (χ i) ≤ t := by
  have y := zero_le_one.trans p.pos
  apply le_trans _ p.enough
  let a := fun i => tariff #S #(dark χ S) Z₀ (χ i)
  have q : ∀ i, 0 ≤ a i := by intro i;unfold a tariff;split <;> positivity
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=a) (subset_univ D)
    (fun i _ _ => q i))
  apply le_trans (b:=∑ i, ((if χ i then #S * Z₀ else 0) + #(dark χ S) * Z₀))
  · apply sum_le_sum
    intro i _
    unfold a tariff
    cases χ i <;> simp
    positivity
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,spend,← dark]
  have k : (0:ℝ) ≤ #S * (#(dark χ univ) + 2 : ℝ) * Z₀ := by positivity
  nlinarith

theorem posting (p : Valid K h e χ f ρ a) (d : Covers χ S Z₀ t)
    (w : Bound r Z₀ #S #(dark χ S) (2 * #(dark χ S) + 2)) :
    Posting (env a,r,z,M) (post (env a,r,z,M)) t := by
  let x : Post F := (env a,r,z,M)
  let l := targets x
  let c := fun k => tariff #S #(dark χ S) Z₀ (shade a.1.1 k)
  have h := coverage p z M r
  have j (i) (y : i ∈ lanes χ r) : Cost (fetch a r (e i)) (c (e i)) := by
    unfold c tariff
    split
    next u => exact cost_black w d.pos (card_pos.mpr d.nonempty) _ u
    next u =>
      have k : 0 < (Wires.black r.1).1 := by
        apply Nat.pos_of_ne_zero
        intro m
        rw [lanes,ite_eq_left m] at y
        exact u ((p.actual.color _).trans (mem_filter.mp y).2)
      exact cost_white w d.pos k _ u
  refine ⟨d.one,Stack.fill l M (answer x),fun i => c (l.2 i),rfl,rfl,?_,?_⟩
  · intro i m
    obtain ⟨k,b,v⟩ := mem_image.mp (h.get m)
    have g : Cost (fetch a r (l.2 i)) (c (l.2 i)) := v ▸ j _ b
    exact ⟨g.1,g.1,_,⟨g,rfl⟩,rfl⟩
  rw [show l = targets (env a,r,z,M) from rfl,h.sum c,sum_image p.actual.inj.injOn]
  simpa only [c,p.actual.color] using sum_tariff d (lanes χ r)

end NR15.Tier.OA
