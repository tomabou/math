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

theorem gate_self (d : b < x.count) (h : Law n x b) :
    gate n x b v (x.flags b).1 = v (x.flags b).1 := by
  rw [h.pin,action d,h.pin,h.one]
  simp [Replace.unit]

theorem untouched (d : b < x.count) (h : Law n x b) (s : Disjoint (arm n x b) Z)
    (w : Fits Z v) (i : Fin n) : gate n x b v i.val = v i.val := by
  have g : pivot n x b ∉ Z := Set.disjoint_left.mp s h.inside
  rw [action d,h.pin,w.2 _ g,zero_mul,add_zero]

theorem entered (d : b < x.count) (h : Law n x b) (s : arm n x b ⊆ Z)
    (w : Fits Z v) : Fits Z (gate n x b v) := by
  refine ⟨carry w.1,fun i g => ?_⟩
  have a : i.val ≠ (pivot n x b).val := fun b => g (Fin.ext b ▸ s h.inside)
  rw [action d,h.pin,w.2 _ g,h.off i (mt (@s i) g)]
  simp [Replace.unit,a]

theorem cancel (r : Run x y σ) (d : k ≤ x.count) (h : Tracks n x y Z k)
    (w : Fits Z v) :
    Fits Z ((Refill.tag x n).product k v) ∧
    ∀ i : Fin n, σ.inverseAt k ((Refill.tag x n).product k v) i.val = v i.val := by
  induction k generalizing v with
  | zero => exact ⟨w,fun _ => rfl⟩
  | succ b ih =>
    have f : b < x.count := d
    have u := h b (by omega)
    have m := r.laws b f
    have a : Fits Z (gate n x b v) := by
      rcases u with g|g
      · exact entered f m g.1 w
      exact ⟨carry w.1,fun i t => (untouched f m g w i).trans (w.2 i t)⟩
    obtain ⟨p,j⟩ := ih f.le (fun l y => h l (by omega)) a
    refine ⟨p,fun i => ?_⟩
    change σ.inverseAt (b+1) ((Refill.tag x n).product b (gate n x b v)) i.val = _
    rw [redress (f.trans_eq r.length.symm),j i,r.here f,j _,r.chip f i]
    rcases u with g|g
    · rw [← (r.fresh b f).pin,← g.2.pin,← g.2.col i,gate_self f m,action f]
      ring
    have l := (r.fresh b f).inside
    rw [r.group b f] at l
    rw [untouched f m g w i,untouched f m g w _,w.2 _ (Set.disjoint_left.mp g l),zero_mul,add_zero]


end NR15.Laurel
