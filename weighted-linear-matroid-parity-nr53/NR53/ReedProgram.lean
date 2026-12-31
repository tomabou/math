import NR53.ReedList
import NR53.StrandIntake

/-! A program assembling the change list from the input packet, the ending strip and the retained grant queue. -/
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

def frontier (z : Source F) (p : Cue.Pool) (roots : Ids) :=
  union3 (items z) p.2.1 roots

def frontCost (z : Source F) (p : Cue.Pool) (roots : Ids) :=
  bill z + p.2.1.1 + roots.1

theorem items_le (z : Source F) : (items z).1 ≤ bill z := by
  refine (Cue.restrict_size ..).trans (le_trans ?_ (room z))
  change (near z).1 ≤ _
  unfold mass
  omega

theorem paid_frontier {G : I → Source F} (a : Paid F r G T)
    (b : Paid F r q T) (d : Paid F r D T)
    (e : ∀ i, (frontCost (G i) (q i) (D i):ℝ) ≤ T i) :
    Paid F r (fun i => frontier (G i) (q i) (D i)) T := by
  have u : ∀ i, (bill (G i):ℝ) ≤ T i :=
    fun i => le_trans (Nat.cast_le.mpr (by unfold frontCost;omega)) (e i)
  have h : Budget T := fun i => ((funded F) (G i)).trans (u i)
  exact paid_union3 h (a.seq (((paid_items F).pull G).mono u)) b.snd.fst d
    (fun i => (Nat.cast_le.mpr (items_le _)).trans (u i))
    (fun i => le_trans (Nat.cast_le.mpr (by unfold frontCost;omega)) (e i))
    (fun i => le_trans (Nat.cast_le.mpr (by unfold frontCost;omega)) (e i))

theorem frontier_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Source F × Cue.Pool × Ids) Reserve.Shelf) (C : ℕ), ∀ z q d,
      (p.run (z,q,d)).1 = frontier z q d ∧ (p.run (z,q,d)).2 ≤ C*frontCost z q d := by
  have a := Paid.input (F:=F) (a:=id (α:=Source F × Cue.Pool × Ids))
    (T:=fun z => (frontCost z.1 z.2.1 z.2.2:ℝ))
  obtain ⟨p,C,t⟩ := paid_frontier a.fst a.snd.fst a.snd.snd (fun _ => le_rfl)
  exact ⟨p,C,fun z q d => ⟨(t (z,q,d)).1,by exact_mod_cast
    (show ((p.run (z,q,d)).2:ℝ) ≤ C*(frontCost z q d:ℝ) from (t (z,q,d)).2)⟩⟩

end NR53.Reserve.Strand
