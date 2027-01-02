import NR53.WideLabTrialLined
import NR53.WideLabTrialFinder

/-! Exact lower-block endpoints for any virtual site in the original cabinet. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Skew Skew.Hubs Wedge Matrix Bands Phys.Bands.Level Tables
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n r D H d e t : ℕ} {i j k : Fin n} {x y : Cabinet F} {a : Tables}
  {L G : Set (Fin n)} {s p : Fin n → ℤ} {C C' : Matrix (Fin n) (Fin n) F}
  {root : Fin n → Fin n} {P : FamilyOut F (Fin n)}
  {u u' : Fin n → Pile F} {T v f : Fin n → Fin n → F} {B : Plate F n}
variable {ι : Type*} {Λ : ι → ℝ} {γ : Fin n → Bool} {δ : ℝ}
namespace Hidden
open Phys.Reader

open Wedge.Spin
variable {ω : Replace.Packet F} {v₀ : Fin n → Fin n → F}

theorem find_block (q : Verified x C root s) (z : r ≤ n) (b : x.1.1.1.1.1 = (n,r))
    (e : s = tones n r) (c : Virtual r H x D d j)
    (positive : 0 < (past x d j).2.1) :
    let a := tables n r D H x
    ∃ z, Collect.Block z (group a) (due n a) (core n a x) j
      (Collect.extract (Roll.layer (keep a x))) := by
  let a := tables n r D H x
  let y := keep a x
  obtain ⟨U,v,g⟩ := directory q z b e D H
  have t : j ∈ roots n a :=
    ⟨(in_virtual q z).mpr ⟨_,_,c,c.1.held⟩,(same q z c c.1.held).1⟩
  have w : 0 < (core n a x j).2.1 := by
    rw [(same q z c c.1.held).2.2.2]
    exact positive
  exact Collect.seek_block (T:=U) (b₀:=Collect.start (Roll.layer y)) q.pairs q.odd
    (held q z b e D H) (fun j u => (g j u).1)
    (fun j u => (g j u).2.1) (fun j u => (g j u).2.2.2) (Nat.lt_succ_self _)
    ⟨∅,_,(fun z => ⟨z,fun _ => rfl⟩),confined_id _ _,Set.empty_disjoint _,Archive.first _⟩
    (Collect.Prefix.refl _) rfl (by intro k e;exact False.elim (Nat.not_lt_zero k e)) t t.2 w

theorem find_lined (q : Verified x C root s) (z : r ≤ n) (b : x.1.1.1.1.1 = (n,r))
    (e : s = tones n r) (c : Virtual r H x D d j)
    (len : ∀ i ∈ cell x d j, (past x d i).1 = t)
    (cost : ∀ i ∈ cell x d j, outside x d i = stretch B.price j t i)
    (data : B.Points (past x d) (cell x d j))
    (info : B.Inside s j (cell x d j) P)
    (low : ∀ i ∈ centers B.pin (cell x d j), Shelf s B.price B.old i (B.cell i) (B.parts i))
    (w : Children C root j (cell x d j) B v v₀)
    (h : Past (past x d) (leafPrice n x) (outside x d) j (cell x d j)) :
    Collect.Lined (originalArchive n (tables n r D H x) x) root (leafPrice n x) s j B
      (cell x d j) C v₀ t := by
  obtain ⟨_,f⟩ := find_block q z b e c (data.exists_at j c.1.held)
  apply f.child (group_eq q z c) q.pairs q.odd c.1.held _ _ _ info low w
  · exact fun _ b => h.previous data info len cost b
  · intro i m
    rw [(same q z c m).2.2.2]
    exact len i m
  · intro i m
    rw [(same q z c m).2.2.1]
    exact cost i m
  exact data.change (fun i m => .inl (congrArg Prod.snd (same q z c m).2.2.2.symm))

end Hidden
end NR53.Branched.Rescan.Period
