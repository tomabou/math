import NR53.WispPatch
import NR53.WispCaught

/-! Build the coefficient memory and collect its support, paying a scalar query for each address. -/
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
open NR53.Front.Look.ScanEnv

abbrev Shears (F : Type) := Mem F × Reserve.Shelf

def collectShears (f : ℕ → F) (d : Ids) : Shears F :=
  (patch 0 f d,gather (fun j => !decide (f j = 0)) Reserve.blank d)

theorem collectShears_hit (f : ℕ → F) (d : Ids) (i : ℕ) :
    hit (collectShears f d).2 i ↔ occurs d i ∧ f i ≠ 0 := by
  simp only [collectShears,clear_gather,Bool.not_eq_true',decide_eq_false_iff_not]

theorem paid_collectShears {u : I → ℕ → F} (d : Paid F r D T) (h : Budget T) (v : Budget U)
    (b : ∀ i, ((D i).1:ℝ)*U i ≤ T i)
    (g : Paid F (fun j : I × ℕ => (r j.1,j.2)) (fun j => u j.1 j.2) (fun j => U j.1)) :
    Paid F r (fun i => collectShears (u i) (D i)) T :=
  (paid_patch (Fixed.lit 0) d h v b g).pair
    (Reserve.paid_gather (f:=fun i j => !decide (u i j = 0)) (fixed_blank.paid _ h) d h v b
      (g.thenFixed Fixed.var.isZero.neg (fun j => v j.1)))

theorem paid_shearAt (a : Paid F r S T) (j : Paid F r J T)
    (v : ∀ i, (queryRate (S i):ℝ) ≤ T i) (h : Budget T) :
    Paid F r (fun i => shearAt (S i) (J i)) T :=
  (j.pair (paid_inspect a j v)).thenFixed (fixed_scalar Fixed.left Fixed.right) h

/-! Uniform extraction on variable length address lists. -/
theorem query_one (s : Surface F) : 1 ≤ queryRate s := by
  unfold queryRate
  omega

theorem collectShears_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F (Surface F × Ids) (Shears F)) (C : ℕ), ∀ s d,
      (p.run (s,d)).1 = collectShears (shearAt s) d ∧
      (p.run (s,d)).2 ≤ C*((d.1+1)*queryRate s) := by
  let I := Surface F × Ids
  let T := fun z : I => (((z.2.1+1)*queryRate z.1:ℕ):ℝ)
  let U := fun z : I => (queryRate z.1:ℝ)
  have h : Budget T := fun z => by
    exact Nat.one_le_cast.mpr (Nat.mul_pos (Nat.succ_pos z.2.1) (query_one z.1))
  have v : Budget U := fun z => Nat.one_le_cast.mpr (query_one z.1)
  have b : ∀ z : I, (z.2.1:ℝ)*U z ≤ T z := fun z => by
    simpa only [T,U,← Nat.cast_mul,Nat.cast_le] using
      Nat.mul_le_mul_right (queryRate z.1) (Nat.le_succ z.2.1)
  have a := Paid.input (F:=F) (a:=id (α:=I)) (T:=T)
  have t := paid_collectShears (u:=fun z : I => shearAt z.1) a.snd h v b
    (paid_shearAt Paid.input.fst.fst Paid.input.snd (fun _ => le_rfl) (fun j => v j.1))
  obtain ⟨p,C,l⟩ := t
  exact ⟨p,C,fun s d => ⟨(l (s,d)).1,by exact_mod_cast
    (show ((p.run (s,d)).2:ℝ) ≤ C*(((d.1+1)*queryRate s:ℕ):ℝ) from (l (s,d)).2)⟩⟩

end NR53.Reserve.Strand
