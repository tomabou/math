import NR15.Tier.OASweep
/-! Iterate over the nested M1 certificate from the last section
towards the first, starting from the original trial itself. -/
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

variable {Z₀ t : ℝ} {a : Input F} {z : State} {u : Label F} {γ : Service F}

variable {L : List (Section I F)} {l : Mem (Label F)}

theorem swept (b : Engine γ n Z₀) (p : Valid K h e χ f ρ a)
    (y : Fintype.card I ≤ n) (w : 1 ≤ Z₀)
    (q : Reached K h Q f Q L T) (m : AllOrNone h Q) (g : Back e L l) :
    ∃ z, Work γ a l L.length z (spend χ Q Z₀) ∧ Sealed K h e f ρ Q z := by
  induction L generalizing Q with
  | nil =>
    cases q with
    | stop S t =>
      exact ⟨seed a,⟨fun _ => seed a,fun _ => 0,rfl,rfl,by simp,
        by simpa using spend_nonneg χ T w⟩,seed_ok p t⟩
  | cons x L ih =>
    cases q with
    | head v o k s t =>
      have z := t.peel p.stars (Subset.refl _) (v.barrier p.stars) k s rfl
      have u := closed_diff m v.closed
      obtain ⟨a₀,d,j⟩ := ih z u g.tail
      have r : Covers χ x.axes Z₀ (spend χ x.axes Z₀) := ⟨w,⟨_,v.atPin⟩,le_rfl⟩
      obtain ⟨a₁,q,k⟩ := serve_ok b p y r v k s o u g.head j
      exact ⟨a₁,spend_diff χ o ▸ d.snoc r.one q,k⟩

abbrev Board (F : Type) := (Env F × Inventory F) × State
def back (x : Inventory F) (j : ℕ) := x.2 (x.1-1-j)
def visitStep (v : (Board F × ℕ) × State) : Step F :=
  ((v.1.1.1.1,back v.1.1.1.2 v.1.2),v.2)
def Sweep (γ : Service F) : Row (Board F) State :=
  Pass (fun v => v.1.2.1) Prod.snd
    (fun x y t => 1 ≤ t ∧ Serve γ (visitStep x) y t)
def board (a : Input F) : Board F :=
  ((env a,(M1.process a.1).1),seed a)

theorem pay_sweep (g : Bill F γ) : Bill F (Sweep γ) :=
  pay_pass (by circuit) Fixed.var.snd
    (pay_once (pay_serve g) visitStep (by unfold visitStep; circuit) id)

theorem back_ok {v : Inventory F} (p : Print e L v) : Back e L (back v) := by
  intro j m
  rw [back,p.1,show L.length - 1 - (L.length-1-j) = j by omega]
  exact p.2 j m

theorem sweep_ok (b : Engine γ n Z₀) (p : Valid K h e χ f ρ a)
    (y : Fintype.card I ≤ n) (w : 1 ≤ Z₀) (u : 1 ≤ t) (d : spend χ univ Z₀ ≤ t) :
    ∃ z, Sweep γ (board a) z t ∧ Sealed K h e f ρ univ z := by
  obtain ⟨L,T,q,o,_⟩ := M1.processed p.actual p.stars p.graded p.single p.source
  obtain ⟨z,⟨s,c,v,l,g,j⟩,k⟩ :=
    swept b p y w q (fun _ _ _ _ => mem_univ _) (back_ok o)
  have e₀ : (board a).1.2.1 = L.length := o.1
  refine ⟨z,⟨u,s,c,v,?_,?_,?_⟩,k⟩
  · exact (congrArg s e₀).trans l
  · exact fun i m => ⟨(g i (e₀ ▸ m)).1,g i (e₀ ▸ m)⟩
  change (∑ i ∈ range (board a).1.2.1,c i) ≤ t
  rw [e₀]
  exact j.trans d

end NR15.Tier.OA
