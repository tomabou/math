import NR15.Roll.Stroke
import NR15.Compact.Paid
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scatter

open NR53 NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open Matrix Finset Wedge Wedge.Spin Phys Front NR15.Reel NR15.Height
open Branched Branched.Refill NR15.Spur NR15.Compact
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
  {n d N H Q b c k l a t q s u r M : ℕ} [NeZero n]
  {i j : Fin n} {V : Fin n → F} {A B K W G : Matrix (Fin n) (Fin n) F}
  {κ : Replace.Packet F} {μ : Fin n → Prop}
  {m : Mem Bool} {Y : Grid F}
  {ι : Type*} {S U : ι → ℝ}
  {n₀ q₀ k₀ H₀ N₀ M₀ : ι → ℕ} {g₀ : ι → Mem Bool}
  {f : ι → Replace.Packet F} {X : ι → Grid F}


def place {Z : Type} (d : Directory) (u v : Mem Z) : Mem Z :=
  scan u (fun j w => store w (row d j) (v (row d j))) (count d)

omit [NeZero n] in
theorem value {Z : Type} (d : Directory) (u v : Mem Z) (i : ℕ)
    (h : Compact.Runs d n) (e : i < n) :
    place d u v i = if mask d i then v i else u i := by
  let R := scan u (fun j w => store w (row d j) (v (row d j)))
  have g (k) : R k i = if ∃ j < k, row d j = i then v i else u i := by
    induction k with
    | zero => simp [R,scan]
    | succ k ih =>
      change store (R k) (row d k) (v (row d k)) i = _
      by_cases x : i = row d k
      · rw [ite_eq_left (show ∃ j < k+1, row d j = i from ⟨_,Nat.lt_succ_self _,x.symm⟩),x,store_same]
      rw [store_other _ _ x,ih]
      congr 1
      exact propext (by simp [Nat.le_iff_lt_or_eq,or_and_right,exists_or,Ne.symm x])
  have eqv : (∃ j < count d, row d j = i) ↔ mask d i := by
    constructor
    · rintro ⟨l,h₁,rfl⟩
      exact (h.valid l h₁).2
    intro w
    exact ⟨_,h.right _ e w⟩
  change R (count d) i = _
  rw [g]
  split_ifs <;> simp_all only [eqv] <;> tauto

omit [NeZero n]
theorem paid_place {Z : Type} {A : Type} {a₀ : ι → A} {D : ι → Directory}
    {u v : ι → Mem Z} (h : Budget S) (hp : Budget U)
    (e : ∀ i, (count (D i):ℝ) * U i ≤ S i)
    (y : Paid F a₀ D S) (z : Paid F a₀ u S)
    (w : Paid F (fun j : Tick (fun i => count (D i)) => (a₀ j.1,row (D j.1) j.2.val))
      (fun j => v j.1 (row (D j.1) j.2.val)) (fun j => U j.1)) :
    Paid F a₀ (fun i => place (D i) (u i) (v i)) S := by
  let a := fun i => (a₀ i,D i)
  let s := fun i => scan (u i) (fun j r => store r (row (D i) j) (v i (row (D i) j)))
  refine (Paid.input.pair y).seq (Paid.loop (a:=a) (n:=fun i => count (D i)) (s:=s) (U:=U)
    h hp 1 (fun i => by simpa using e i) Paid.input.snd.fst.fst.fst (Paid.input.fst.seq z) ?_)
  let B := fun j : Tick (fun i => count (D i)) => ((a j.1,j.2.val),s j.1 j.2.val)
  let T := fun j : Tick (fun i => count (D i)) => U j.1
  have b : Budget T := fun j => hp j.1
  have r := Paid.input (F:=F) (a:=B) (T:=T)
  have p := (r.fst.fst.snd.fst.fst.snd.pair r.fst.snd).seq ((Fixed.get .left .right).paid _ b)
  have j := (r.fst.fst.fst.pair p).seq w
  exact ((r.snd.pair p).pair j).seq ((Fixed.put Fixed.left.fst Fixed.left.snd .right).paid _ b)


end NR15.Scatter
