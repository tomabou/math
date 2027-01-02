import NR15.Laurel.Run

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

theorem Run.sync (r : Run x y σ) (d : k ≤ x.count) (h : Tracks n x y Z k)
    (w : ∀ i ∈ Z, x.table.2 i.val = y.table.2 i.val) :
    Vote.Sync x y (Function.Embedding.refl (Fin n)) Z k k := by
  induction k with
  | zero => exact Vote.Sync.start (fun _ _ e => e) w
  | succ b ih =>
    have f : b < x.count := d
    have g := f.trans_eq r.count
    have p := ih f.le (fun j e => h j (by omega))
    rcases h b (Nat.lt_succ_self _) with a|a
    · exact p.step f g (r.pair f a.2)
    apply (p.left f (fun _ z m => Set.disjoint_left.mp a m z)).right g
    intro i w h
    change i ∈ arm n y b at h
    rw [r.group b f] at h
    exact Set.disjoint_left.mp a h w

theorem Run.worth (r : Run x y σ) (d : k ≤ x.count)
    (w : σ.charge 0 i = y.table.2 i.val) : σ.charge k i = y.price n k i := by
  induction k with
  | zero => exact w
  | succ b ih =>
    have f : b < x.count := d
    have a := (r.here f).trans (r.axes _).symm
    have m : σ.group b i ↔ Selected y n b i := r.cover b f i
    rw [σ.price_at (f.trans_eq r.length.symm) a,Vote.price_succ, (r.fresh b f).pin]
    simp only [stretch,ih f.le,r.span b f,m,Fin.val_inj]

theorem unpaid (r : (Refill.tag x n).Feed Δ π H σ)
    (b : k < x.count) (a : ∀ i : Fin n, Selected x n k i → i ∉ Δ) :
    σ.target k = (x.flags k).2.2.1 := by
  have y : Exactly Δ {i | (Refill.tag x n).zone k i} [] :=
    fun i => iff_of_false List.not_mem_nil (fun w => a i w.1 w.2)
  have e := r.price k b [] (by simp) y
  simp at e
  exact e


end NR15.Laurel
