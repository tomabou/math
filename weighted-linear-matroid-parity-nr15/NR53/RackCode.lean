import NR53.RackRoutes
import NR53.RackInit
import NR53.BriarLabel

/-! Initialize a live directory once and index moved items without charging for unaffected cells. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve.Strand
open Front OrderTree Splice Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l : ℕ} {d : Ids}
variable {H : ℕ} {a : Strip F} {b : Fin n → Fin n} {l₁ : Union.Links}
open Skew.Hubs.Strand
variable {Y : Type} {r : I → X} {A : I → Strip F} {D : I → Ids}
  {K : I → ℕ} {V : I → Links} {L : I → Union.Links} {U : I → ℝ}
  {B : I → Mem ℕ} {C : I → Mem ℕ} {Z : I → Display F}
open Front.Look Scope Reserve.Panel
variable {G : I → Front.Data F} {P : I → Tablet F} {W : I → ℕ}
  {Q : I → Front.Card F} {J : I → ℕ} {Ω : I → Scope.Plate F}
open NR53.OrderTree.Log.Renew
variable {p : Cue.Pool} {q : I → Cue.Pool} {S : I → Surface F} {m₀ n₀ : I → ℕ}
variable {M : I → Splice.Manual F} {V₀ : I → Mem Recall.Label} {A₀ : I → Reserve.Header}
  {W₀ : I → Bool}
variable {file : Reserve.Shelf} {loc : Mem ℕ} {u v t₁ K₀ K₁ : ℕ} {Q₀ : Reserve.Index}
open Reserve.Bundle Classical
variable {T₀ : I → Register} {R₀ : I → ℕ → ℕ} {p₀ : Register} {p₁ : Mem ℕ} {k₀ : ℕ}

def regroup (a : Filing) (q : Routes) :=
  let d := Bundle.expand a.2.1 q.2.1
  (mergeFiles a q d.1,d)

theorem paid_regroup {A : I → Filing} {Z₀ : I → Routes} (a : Paid F r A T)
    (q : Paid F r Z₀ T) (h : Budget T)
    (b : ∀ i, (listCost (A i).2.1 (Z₀ i).2.1:ℝ) ≤ T i) :
    Paid F r (fun i => regroup (A i) (Z₀ i)) T := by
  have d := Bundle.paid_expand a.snd.fst q.snd.fst h b
  refine (paid_mergeFiles a q d.fst h (fun i => ?_)).pair d
  apply le_trans _ (b i)
  apply Nat.cast_le.mpr
  apply (expand_le ..).trans
  exact sum_le_sum fun _ _ => Nat.le_succ _

/-! A uniform batch program for all ambient sizes and routing tables. -/
theorem regroup_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Filing × Routes) (Filing × Reserve.Shelf)) (C : ℕ), ∀ a q,
      (p.run (a,q)).1 = regroup a q ∧
      (p.run (a,q)).2 ≤ C*(listCost a.2.1 q.2.1+1) := by
  let T := fun z : Filing × Routes => ((listCost z.1.2.1 z.2.2.1+1:ℕ):ℝ)
  have a := Paid.input (F:=F) (a:=id (α:=Filing × Routes)) (T:=T)
  obtain ⟨p,C,t⟩ := paid_regroup a.fst a.snd (fun _ => by simp [T])
    (fun _ => Nat.cast_le.mpr (Nat.le_succ _))
  exact ⟨p,C,fun x y => ⟨(t (x,y)).1,by exact_mod_cast
    (show ((p.run (x,y)).2:ℝ) ≤ C*((listCost x.2.1 y.2.1+1:ℕ):ℝ) from (t (x,y)).2)⟩⟩

end NR53.Reserve.Strand
