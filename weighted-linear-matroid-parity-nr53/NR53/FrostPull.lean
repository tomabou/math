import NR53.FrostFront
import NR53.Cabinet

/-! Construct the sparse directory and flatten it, measuring the sum of visited list lengths. -/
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
variable {b₄ : Filing} {T₄ : I → Filing} {S₄ : I → Reserve.Index} {R₄ : I → Mem (Pile F)}
  {z₄ : Reserve.Index} {q₄ w₄ : Mem ℕ}

section
variable {G₀ : I → Reserve.Index}

theorem paid_inspectAt (a : Paid F r G₀ T) (q : Paid F r B T) (l : Paid F r S₄ T)
    (d : Paid F r D T) (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F r (fun i => inspectAt (G₀ i) (B i) (S₄ i) (D i)) T := by
  apply (a.pair (q.pair (l.pair d))).seq
  apply paid_patch (u:=fun i => bucketFor (G₀ i) (B i) (S₄ i)) (D:=D)
    (U:=fun _ => 1) fixed_blank Paid.input.snd.snd.snd h (fun _ => le_rfl)
    (fun i => by rw [mul_one];exact b i)
  exact (fixed_bucketFor Fixed.left.fst Fixed.left.snd.fst Fixed.left.snd.snd.fst
    Fixed.right).paid _ (fun _ => le_rfl)

theorem paid_inspectMembers (a : Paid F r G₀ T) (q : Paid F r B T) (l : Paid F r S₄ T)
    (d : Paid F r D T) (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i)
    (z : ∀ i, (listCost (inspectAt (G₀ i) (B i) (S₄ i) (D i)) (D i):ℝ) ≤ T i) :
    Paid F r (fun i => inspectMembers (G₀ i) (B i) (S₄ i) (D i)) T :=
  Bundle.paid_expand (paid_inspectAt a q l d h b) d h z

end

/-! On listed group members, compare the previous label with the saved child pointer and apply only actual changes. -/
def separateAt (old child : Mem ℕ) (i : ℕ) := !decide (old i = child i)
def pointers (q : Mem (Pile F)) (i : ℕ) := (Pile.top (q i)).2.1
def changeList (old child : Mem ℕ) (d : Ids) :=
  gather (separateAt old child) Reserve.blank d
def pullFiles (a : Filing) (child : Mem ℕ) (d : Ids) :=
  (refile a child d,changeList a.1 child d)

theorem pull_hit (old child : Mem ℕ) (d : Ids) (i : ℕ) :
    hit (changeList old child d) i ↔ occurs d i ∧ old i ≠ child i := by
  simp only [changeList,clear_gather,separateAt,Bool.not_eq_true',decide_eq_false_iff_not]

theorem fixed_pointers {A : X → Mem (Pile F)} {i : X → ℕ}
    (a : Fixed F A) (j : Fixed F i) : Fixed F (fun x => pointers (A x) (i x)) :=
  (Front.top_cost (a.get j)).snd.fst

theorem paid_pullFiles (a : Paid F r T₄ T) (d : Paid F r D T)
    (h : Budget T) (v : Budget U) (b : ∀ i, ((D i).1:ℝ)*U i ≤ T i)
    (g : Paid F (fun j : I × ℕ => (r j.1,j.2)) (fun j => R₀ j.1 j.2) (fun j => U j.1)) :
    Paid F r (fun i => pullFiles (T₄ i) (R₀ i) (D i)) T := by
  refine (paid_refile a d h v b g).pair ?_
  apply (a.pair (Paid.input.pair d)).seq
  apply Reserve.paid_gather (f:=fun i => separateAt (T₄ i).1 (R₀ i))
    (fixed_blank.paid _ h) Paid.input.snd.snd h v b
  let J := I × ℕ
  have p := Paid.input (F:=F) (T:=fun j : J => U j.1)
    (a:=fun j : J => ((T₄ j.1,r j.1,D j.1),j.2))
  have w := (p.fst.snd.fst.pair p.snd).seq g
  exact ((p.fst.fst.fst.pair p.snd).pair w).thenFixed
    ((Fixed.left.fst.get Fixed.left.snd).eq Fixed.right).neg (fun j => v j.1)

/-! Compose the sparse member scan with individual reads of the visible stack frame. -/
abbrev PullIn (F : Type) := Filing × Mem (Pile F) × Mem ℕ × Reserve.Index × Ids

def choices (z : PullIn F) :=
  inspectMembers z.1.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

def releaseFiles (z : PullIn F) :=
  pullFiles z.1 (pointers z.2.1) (choices z).1

def visitsCost (z : PullIn F) :=
  listCost (inspectAt z.1.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) z.2.2.2.2 + z.2.2.2.2.1 + 1

theorem choices_le (z : PullIn F) : (choices z).1.1 ≤ visitsCost z := by
  apply (expand_le ..).trans
  refine le_trans ?_ ((Nat.le_add_right ..).trans (Nat.le_succ _))
  exact sum_le_sum fun _ _ => Nat.le_succ _

theorem release_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (PullIn F) (Filing × Reserve.Shelf)) (C : ℕ), ∀ z,
      (p.run z).1 = releaseFiles z ∧ (p.run z).2 ≤ C*visitsCost z := by
  let T := fun z : PullIn F => (visitsCost z:ℝ)
  have h : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have a := Paid.input (F:=F) (a:=id (α:=PullIn F)) (T:=T)
  have m : Paid F id choices T := paid_inspectMembers a.fst.snd.fst a.snd.snd.fst a.snd.snd.snd.fst
    a.snd.snd.snd.snd h (fun _ => Nat.cast_le.mpr ((Nat.le_add_left ..).trans (Nat.le_succ _)))
    (fun _ => Nat.cast_le.mpr ((Nat.le_add_right ..).trans (Nat.le_succ _)))
  have d := paid_pullFiles (U:=fun _ => 1) (R₀:=fun z : PullIn F => pointers z.2.1)
    a.fst m.fst h (fun _ => le_rfl)
    (fun z => by rw [mul_one];exact Nat.cast_le.mpr (choices_le z))
    ((fixed_pointers Fixed.left.snd.fst Fixed.right).paid _ (fun _ => le_rfl))
  obtain ⟨p,C,t⟩ := d
  exact ⟨p,C,fun z => ⟨(t z).1,by exact_mod_cast
    (show ((p.run z).2:ℝ) ≤ C*(visitsCost z:ℝ) from (t z).2)⟩⟩

end NR53.Reserve.Strand
