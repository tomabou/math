import NR53.PageSparseChange

/-! Visit the table cuts in reverse order. Each row stores the negative of the mass above this cut, so only differences are used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
namespace Compressed
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}
open Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)}

section

abbrev Stock (F : Type) := Mem ℤ × Book F

def sampleAt (M : Mem (Pile F)) (N : ℕ) (b : Mem ℤ) : Mem (ℕ × F) :=
  tab (0,0) N (fun i => (0,-Phys.Reader.Collect.Balance.probe (M i) (b i)))

def rewind (v : Lists F) (k : ℕ) (b : Mem ℤ) :=
  tab 0 v.1.1.width (fun i => b i + partSpan v k i)

def prepend (M : Mem (Pile F)) (v : Lists F) (k : ℕ) (s : Stock F) : Stock F :=
  let b := rewind v k s.1
  (b,store s.2 (cut v.1.2.2 k) (sampleAt M v.1.1.width b))

def reverseWalk (M : Mem (Pile F)) (v : Lists F) :=
  scan ((fun _ => 0),fun _ => sampleAt M v.1.1.width (fun _ => 0))
    (fun j => prepend M v (v.1.2.2.1-(j+1)))

def samples (M : Mem (Pile F)) (v : Lists F) := (reverseWalk M v v.1.2.2.1).2

def ValidStock (M : Mem (Pile F)) (v : Lists F) (j : ℕ) (s : Stock F) :=
  let x := v.1.1
  let d := v.1.2.2
  ∀ i : Fin x.width, s.1 i.val = suffix x.1 i.val (cut d j) ∧
    ∀ k, j ≤ k → k ≤ d.1 → (s.2 (cut d k) i.val).2 = changeAt M x i.val (cut d k)

variable {v₀ : Lists F} {s₀ : Stock F}

set_option maxHeartbeats 800000 in
theorem stock_zero (M : Mem (Pile F)) (v : Lists F) (g : ProperRanks v.1) :
    ValidStock M v v.1.2.2.1 (reverseWalk M v 0) := by
  have l : cut v.1.2.2 v.1.2.2.1 = v.1.1.count := g.exact.last.trans g.last
  intro i
  simp only [reverseWalk,scan]
  refine ⟨?_,?_⟩
  · rw [l];exact (suffix_end _ _).symm
  intro k a b
  rw [Nat.le_antisymm b a,l]
  simp only [sampleAt,tab_in _ _ i.isLt,changeAt,show v.1.1.count = v.1.1.1.1 from rfl,suffix_end]

theorem stock_step (g : ProperRanks v₀.1)
    (w : ValidStock M v₀ (j+1) s₀)
    (h : ∀ i : Fin v₀.1.1.width,
      suffix v₀.1.1.1 i.val (cut v₀.1.2.2 j) =
        suffix v₀.1.1.1 i.val (cut v₀.1.2.2 (j+1)) + partSpan v₀ j i.val) :
    ValidStock M v₀ j (prepend M v₀ j s₀) := by
  intro i
  have e : rewind v₀ j s₀.1 i.val = suffix v₀.1.1.1 i.val (cut v₀.1.2.2 j) := by
    rw [rewind,tab_in _ _ i.isLt,(w i).1,h]
  refine ⟨e,?_⟩
  intro k a b
  dsimp only [prepend]
  rcases a.eq_or_lt with rfl|a
  · rw [store_same,sampleAt,tab_in _ _ i.isLt]
    dsimp only
    rw [e];rfl
  rw [store_other _ _ (ahead g a b).ne']
  exact (w i).2 k a b

end

/-! A single reverse scan recovers all the differences requested by the forward replacement program. -/
theorem stock_at (v : ValidInput lit x U) (M : Mem (Pile F))
    (h : j ≤ (table (build lit x)).1) :
    let z := packetStart (lit,x)
    ValidStock M z ((table (build lit x)).1-j) (reverseWalk M z j) := by
  let z := packetStart (lit,x)
  let d := table (build lit x)
  have q := bare_ranks _ (ranking_valid v)
  change j ≤ d.1 at h
  induction j with
  | zero => exact stock_zero M z q
  | succ j ih =>
    have t : d.1-(j+1) < d.1 := by omega
    have e : d.1-j = d.1-(j+1)+1 := by omega
    have a := ih (by omega)
    change ValidStock M z (d.1-j) (reverseWalk M z j) at a
    rw [e] at a
    exact stock_step q a (fun i => span_eq v i (q.exact.walk _ t))

theorem right_samples (v : ValidInput lit x U) (g : Uses x.width x.1 M) :
    RightSums lit x (samples M (packetStart (lit,x))) := by
  let z := packetStart (lit,x)
  let d := table (build lit x)
  intro k h i l t
  have a := stock_at v M (le_refl d.1)
  change ValidStock M z (d.1-d.1) (reverseWalk M z d.1) at a
  rw [Nat.sub_self] at a
  let c : Fin x.width := ⟨i,l⟩
  have u := (a c).2
  change k < d.1 at h
  change ((reverseWalk M z d.1).2 (cut d (k+1)) c.val).2 -
    ((reverseWalk M z d.1).2 (cut d k) c.val).2 = _
  refine (congrArg₂ (· - ·) (u (k+1) (Nat.zero_le _) h) (u k (Nat.zero_le _) h.le)).trans ?_
  have q := (ranking_valid v).exact.walk k h
  have b : cut d (k+1) = cut d k + len d k + 1 := q.add
  refine interval_change v g c (j:=cut d k) (k:=cut d (k+1)) (by omega)
    (q.upper.trans (v.source.toOutline.limit q.page)) ?_
  intro o r w
  rw [v.source.pin _ q.page _ (q.lower.trans r) (w.trans_le q.upper)]
  exact fun e => t (e.trans (v.source.pivot _ q.page).symm)

end Compressed
end Pages

end NR53.Postorder.Split
