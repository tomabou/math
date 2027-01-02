import NR53.ReedDiff
import NR53.AxleDevice
import NR53.AxleSample

/-! Tabulation at listed indices with an arbitrary scalar or record as the default. -/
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

open Classical

def patch {Y : Type} (z : Y) (v : ℕ → Y) (d : Ids) :=
  NR53.Tape.fold (fun s i => store s i (v i)) (fun _ => z) d

theorem patch_read {Y : Type} (z : Y) (v : ℕ → Y) (d : Ids) (i : ℕ) :
    patch z v d i = if Reserve.occurs d i then v i else z := by
  classical
  obtain ⟨n,a⟩ := d
  induction n with
  | zero => simp [patch,NR53.Tape.fold,scan,Reserve.occurs]
  | succ n ih =>
    change store (patch z v (n,a)) (a n) (v (a n)) i = _
    by_cases e : i = a n
    · subst i
      rw [store_same,ite_eq_left (show Reserve.occurs (n+1,a) (a n) from ⟨n,Nat.lt_succ_self n,rfl⟩)]
    rw [store_other _ _ e,ih]
    have b : Reserve.occurs (n+1,a) i ↔ Reserve.occurs (n,a) i := by
      simp only [Reserve.occurs,Nat.exists_lt_succ_right,Ne.symm e,or_false]
    by_cases t : Reserve.occurs (n,a) i
    · rw [ite_eq_left t,ite_eq_left (b.mpr t)]
    rw [ite_eq_right t,ite_eq_right (mt b.mp t)]

theorem paid_patch {Y : Type} {z : Y} {u : I → ℕ → Y}
    (a : Fixed F (fun _ : X => z)) (d : Paid F r D T)
    (h : Budget T) (v : Budget U) (b : ∀ i, ((D i).1:ℝ)*U i ≤ T i)
    (g : Paid F (fun j : I × ℕ => (r j.1,j.2)) (fun j => u j.1 j.2) (fun j => U j.1)) :
    Paid F r (fun i => patch z (u i) (D i)) T := by
  apply NR53.Tape.paid_fold (f:=fun i s j => store s j (u i j)) h v d (a.empty.paid _ h) b
  let J := I × Mem Y × ℕ
  have p := Paid.input (F:=F) (T:=fun j : J => U j.1)
    (a:=fun j : J => (r j.1,j.2.1,j.2.2))
  have y := (p.fst.pair p.snd.snd).seq (g.pull fun j : J => (j.1,j.2.2))
  exact (p.snd.pair y).thenFixed (Fixed.left.fst.put Fixed.left.snd Fixed.right) (fun j => v j.1)

end NR53.Reserve.Strand
