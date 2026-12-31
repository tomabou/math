import NR53.RackStore
import NR53.WispPatch

/-! Local edits are fixed programs, with the cost of computing the key supplied separately. -/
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

theorem fixed_blankRegister : Fixed F (fun _ : X => blankRegister) :=
  Reserve.fixed_base.pair (Fixed.num 0).empty.empty

theorem fixed_markBin {W : X → Register} {u j : X → ℕ} (b : Bool)
    (z : Fixed F W) (h : Fixed F u) (l : Fixed F j) :
    Fixed F (fun x => markBin b (W x) (u x) (j x)) := by
  have g := (z.fst.get h).pair (z.snd.get h)
  have e := (Fixed.bit b).branch (fixed_insertItem g l) (fixed_dropItem g l)
  exact (z.fst.put h e.fst).pair (z.snd.put h e.snd)

theorem paid_updates (add : Bool) (a : Paid F r T₀ T) (d : Paid F r D T)
    (h : Budget T) (v : Budget U) (b : ∀ i, ((D i).1:ℝ)*U i ≤ T i)
    (g : Paid F (fun j : I × ℕ => (r j.1,j.2)) (fun j => R₀ j.1 j.2) (fun j => U j.1)) :
    Paid F r (fun i => updates add (T₀ i) (R₀ i) (D i)) T := by
  apply NR53.Tape.paid_fold (f:=fun i a j => markBin add a (R₀ i j) j) h v d a b
  let J := I × Register × ℕ
  have p := Paid.input (F:=F) (T:=fun j : J => U j.1)
    (a:=fun j : J => (r j.1,j.2.1,j.2.2))
  have y := (p.fst.pair p.snd.snd).seq (g.pull fun j : J => (j.1,j.2.2))
  exact (p.snd.pair y).thenFixed (fixed_markBin add Fixed.left.fst Fixed.right Fixed.left.snd)
    (fun j => v j.1)

/-! Overwrite the labels only on a supplied list, retaining the other entries. -/
def overWrite {Y : Type} (z : Mem Y) (v : ℕ → Y) (d : Ids) :=
  NR53.Tape.fold (fun s i => store s i (v i)) z d

theorem overWrite_read {Y : Type} (z : Mem Y) (v : ℕ → Y) (d : Ids) (i : ℕ) :
    overWrite z v d i = if Reserve.occurs d i then v i else z i := by
  classical
  obtain ⟨n,a⟩ := d
  induction n with
  | zero => simp [overWrite,NR53.Tape.fold,scan,Reserve.occurs]
  | succ n ih =>
    change store (overWrite z v (n,a)) (a n) (v (a n)) i = _
    by_cases e : i = a n
    · subst i
      rw [store_same,ite_eq_left (show Reserve.occurs (n+1,a) (a n) from ⟨n,Nat.lt_succ_self n,rfl⟩)]
    rw [store_other _ _ e,ih]
    have b : Reserve.occurs (n+1,a) i ↔ Reserve.occurs (n,a) i := by
      simp only [Reserve.occurs,Nat.exists_lt_succ_right,Ne.symm e,or_false]
    by_cases t : Reserve.occurs (n,a) i
    · rw [ite_eq_left t,ite_eq_left (b.mpr t)]
    rw [ite_eq_right t,ite_eq_right (mt b.mp t)]

theorem paid_overWrite {Y : Type} {z : I → Mem Y} {u : I → ℕ → Y}
    (a : Paid F r z T) (d : Paid F r D T)
    (h : Budget T) (v : Budget U) (b : ∀ i, ((D i).1:ℝ)*U i ≤ T i)
    (g : Paid F (fun j : I × ℕ => (r j.1,j.2)) (fun j => u j.1 j.2) (fun j => U j.1)) :
    Paid F r (fun i => overWrite (z i) (u i) (D i)) T := by
  apply NR53.Tape.paid_fold (f:=fun i s j => store s j (u i j)) h v d a b
  let J := I × Mem Y × ℕ
  have p := Paid.input (F:=F) (T:=fun j : J => U j.1)
    (a:=fun j : J => (r j.1,j.2.1,j.2.2))
  have y := (p.fst.pair p.snd.snd).seq (g.pull fun j : J => (j.1,j.2.2))
  exact (p.snd.pair y).thenFixed (Fixed.left.fst.put Fixed.left.snd Fixed.right) (fun j => v j.1)

end NR53.Reserve.Strand
