import NR15.Bluff.Def
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Bluff


open NR53 NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run NR15.Ledge
open NR53.Phys.Bands.Level (boundary depth)
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d l j r t b : ℕ}
  {x : Cabinet F} {i z : Fin n} {Z : Set (Fin n)} {s : Ids} {f : Mem Bool}
  {I : Type*} {X Y : Type} {a : I → X} {T U V : I → ℝ} {p : I → Cabinet F}
  {h : I → Ids} {c k e : I → ℕ} {o : I → Mem ℕ}
set_option maxHeartbeats 65000

theorem peak_le :
    peak x r s ≤ t ↔ ∀ j < s.1, boundary x r (s.2 j) ≤ t := by
  unfold peak
  generalize s.1 = m
  induction m with
  | zero => simp [scan]
  | succ m ih => rw [scan,max_le_iff,ih,Nat.forall_lt_succ_right]

theorem le_base :
    t ≤ base x r b d ↔ t ≤ depth x r ∧ ∀ j < d, b < boundary x r j → t ≤ boundary x r j := by
  unfold base
  induction d with
  | zero => simp [scan]
  | succ m ih =>
    rw [scan,Nat.forall_lt_succ_right]
    split <;> simp_all [and_assoc]

theorem peak_eq (u : Lists f n s) (p₀ : ∀ z : Fin n, f z.val = true ↔ z ∈ Z) :
    peak x i.val s = risk x Z i := by
  apply le_antisymm
  · rw [peak_le]
    intro j v
    have a := u.valid j v
    let z : Fin n := ⟨s.2 j,a.1⟩
    rw [risk]
    exact Finset.le_sup (s:=Z.toFinset) (b:=z) (f:=fun z : Fin n => boundary x i.val z.val)
      (Set.mem_toFinset.mpr ((p₀ z).mp a.2))
  · rw [risk,Finset.sup_le_iff]
    intro z m
    obtain ⟨j,v,t⟩ := u.all z.val z.isLt ((p₀ z).mpr (Set.mem_toFinset.mp m))
    rw [←t]
    exact (peak_le (x:=x) (r:=i.val) (s:=s)).mp le_rfl j v

theorem base_eq (w : d ≤ n) :
    base x i.val (risk x Z i) d = second x d Z i := by
  apply le_antisymm
  · have g : second x d Z i ∈ edge x d Z i := min'_mem (edge x d Z i) (Finset.insert_nonempty _ _)
    obtain y|h := mem_insert.mp g
    · rw [y]
      exact ((le_base (x:=x) (r:=i.val) (d:=d) (b:=risk x Z i)).mp le_rfl).1
    obtain ⟨z,m,v⟩ := mem_image.mp h
    rw [←v]
    exact ((le_base (x:=x) (r:=i.val) (d:=d) (b:=risk x Z i)).mp le_rfl).2 z.val (mem_filter.mp m).2.1 (mem_filter.mp m).2.2
  · rw [le_base]
    refine ⟨min'_le _ _ (mem_insert_self _ _),fun j h a => ?_⟩
    exact small (z:=⟨j,h.trans_le w⟩) h a


end NR15.Bluff
