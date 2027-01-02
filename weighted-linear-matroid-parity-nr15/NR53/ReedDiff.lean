import NR53.ReedList
import NR53.DualSelectCounts

/-! Filter a change list with two individual order-tree membership tests. No scanning of an order tree occurs. -/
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

open OrderTree
def unmatched (a b : Log.Book) (k : ℕ) := Log.member a k && !Log.member b k

def delta (a b : Log.Book) (d : Ids) := gather (unmatched a b) Reserve.blank d

theorem delta_hit (a b : Log.Book) (d : Ids) (i : ℕ) :
    hit (delta a b d) i ↔ occurs d i ∧ Log.member a i = true ∧ ¬Log.member b i = true := by
  rw [delta,clear_gather,unmatched,Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true]

theorem delta_exact (a b : Log.Book) (d : Ids) : Exact (delta a b d) :=
  (gather_spec _ blank_exact _).1

theorem paid_delta {G H : I → Log.Book} (a : Paid F r G T) (b : Paid F r H T)
    (d : Paid F r D T) (h : Budget T) (l : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F r (fun i => delta (G i) (H i) (D i)) T := by
  apply (a.pair (b.pair d)).seq
  have v : Budget (fun _ : I => (1:ℝ)) := fun _ => le_rfl
  have z := Fixed.var (F:=F) (X:=(Log.Book × Log.Book × Ids) × ℕ)
  have t := (Log.fixed_member z.fst.fst z.snd).both (Log.fixed_member z.fst.snd.fst z.snd).neg
  exact Reserve.paid_gather (V:=fun _ => 1) (f:=fun i => unmatched (G i) (H i))
    (Reserve.fixed_blank.paid _ h) Paid.input.snd.snd h v
    (fun i => by rw [mul_one];exact l i) (t.paid _ (fun _ => le_rfl))

def flipLists (a b : Log.Book) (d : Ids) := (delta b a d,delta a b d)

theorem flip_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Log.Book × Log.Book × Ids) (Reserve.Shelf × Reserve.Shelf)) (C : ℕ),
      ∀ a b d, (p.run (a,b,d)).1 = flipLists a b d ∧
      (p.run (a,b,d)).2 ≤ C*(d.1+1) := by
  let z := id (α:=Log.Book × Log.Book × Ids)
  let T := fun d : Log.Book × Log.Book × Ids => ((d.2.2.1+1:ℕ):ℝ)
  have h : Budget T := fun _ => by simp [T]
  have v : ∀ i, ((z i).2.2.1:ℝ) ≤ T i := fun _ => Nat.cast_le.mpr (Nat.le_succ _)
  have a := Paid.input (F:=F) (a:=z) (T:=T)
  have l := paid_delta a.snd.fst a.fst a.snd.snd h v
  obtain ⟨p,C,t⟩ := l.pair (paid_delta a.fst a.snd.fst a.snd.snd h v)
  exact ⟨p,C,fun x y d => ⟨(t (x,y,d)).1,by exact_mod_cast
    (show ((p.run (x,y,d)).2:ℝ) ≤ C*((d.1+1:ℕ):ℝ) from (t (x,y,d)).2)⟩⟩

end NR53.Reserve.Strand
