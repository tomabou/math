import NR53.VergeKeys
import NR53.DawnQuery

/-! Recompute only the lists keyed by touched representatives. -/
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
variable {r₅ : I → Mem ℕ} {m₅ : I → Filing}
variable {b₅ : Filing} {v₅ : I → Filing} {g₅ : I → Log.Book}
  {b₆ : I → Bundle.Directory} {f₅ : Mem ℕ} {r₆ : I → Reserve.Shelf}
open Front.Look.ScanEnv
variable {a₆ : Filing} {k₆ : Log.Book} {x₆ : Bundle.Directory}

def refresh (a : Filing) (g : Log.Book) (q : Filing) (u : Bundle.Directory) (d : Ids) :=
  (overWrite u.1 (byKey a g q true) d,overWrite u.2 (byKey a g q false) d)

theorem refresh_at (v : Bool) (k : ℕ) :
    Bundle.choose (refresh a₆ k₆ b₅ x₆ d) v k =
      if occurs d k then byKey a₆ k₆ b₅ v k else Bundle.choose x₆ v k := by
  cases v <;> exact overWrite_read ..

set_option maxHeartbeats 800000 in
theorem paid_refresh (a : Paid F r T₄ T) (g : Paid F r g₅ T) (q : Paid F r m₅ T)
    (u : Paid F r b₆ T) (d : Paid F r D T) (h : Budget T) (b : ∀ i, ((D i).1:ℝ) ≤ T i) :
    Paid F r (fun i => refresh (T₄ i) (g₅ i) (m₅ i) (b₆ i) (D i)) T := by
  apply (a.pair (g.pair (q.pair (u.pair d)))).seq
  have z := Fixed.var (F:=F) (X:=(Filing × Log.Book × Filing × Bundle.Directory × Ids) × ℕ)
  have f (v : Bool) := fixed_byKey z.fst.fst z.fst.snd.fst z.fst.snd.snd.fst v z.snd
  have m : Budget (fun _ : I => (1:ℝ)) := fun _ => le_rfl
  have l : ∀ i, ((D i).1:ℝ)*1 ≤ T i := by simpa using b
  exact (paid_overWrite (z:=fun i => (b₆ i).1) (D:=D) (u:=fun i => byKey (T₄ i) (g₅ i) (m₅ i) true)
    Paid.input.snd.snd.snd.fst.fst Paid.input.snd.snd.snd.snd h m l
    ((f true).paid _ (fun _ => le_rfl))).pair
    (paid_overWrite (z:=fun i => (b₆ i).2) (D:=D) (u:=fun i => byKey (T₄ i) (g₅ i) (m₅ i) false)
      Paid.input.snd.snd.snd.fst.snd Paid.input.snd.snd.snd.snd h m l
      ((f false).paid _ (fun _ => le_rfl)))

/-! A complete two-sided directory update, billed by the edit-list length. -/
abbrev SortedSides := Filing × Bundle.Directory
abbrev Transfer := ((ℕ × Mem ℕ × Mem ℕ) × Filing × Log.Book) × SortedSides × Ids

def repaint (z : Transfer) : SortedSides :=
  let r := z.1.1.1
  let a := z.1.1.2.1
  let b := z.1.1.2.2
  let u := reindexSides r b z.2.1.1 z.2.2
  (u,refresh z.1.2.1 z.1.2.2 u z.2.1.2 (stamps a b z.2.2).1)

theorem repaint_program (F : Type) [Field F] [DecidableEq F] :
    ∃ (p : Code F Transfer SortedSides) (C : ℕ), ∀ z,
      (p.run z).1 = repaint z ∧ (p.run z).2 ≤ C*(3*z.2.2.1+1) := by
  let T := fun z : Transfer => ((3*z.2.2.1+1:ℕ):ℝ)
  have h : Budget T := fun _ => Nat.one_le_cast.mpr (Nat.succ_pos _)
  have u : ∀ z : Transfer, (z.2.2.1:ℝ) ≤ T z := fun z =>
    Nat.cast_le.mpr (show z.2.2.1 ≤ 3*z.2.2.1+1 by omega)
  have z := Paid.input (F:=F) (a:=id (α:=Transfer)) (T:=T)
  have d := z.snd.snd
  have b := z.fst.fst.snd.snd
  have q := paid_reindexSides z.snd.fst.fst d z.fst.fst.fst b h u
  have m := paid_stamps z.fst.fst.snd.fst b d h u
  have f := paid_refresh z.fst.snd.fst z.fst.snd.snd q z.snd.fst.snd m.fst h
    (fun i => Nat.cast_le.mpr ((stamps_le ..).trans (Nat.le_succ _)))
  obtain ⟨p,C,t⟩ := q.pair f
  exact ⟨p,C,fun x => ⟨(t x).1,by exact_mod_cast
    (show ((p.run x).2:ℝ) ≤ C*((3*x.2.2.1+1:ℕ):ℝ) from (t x).2)⟩⟩

end NR53.Reserve.Strand
