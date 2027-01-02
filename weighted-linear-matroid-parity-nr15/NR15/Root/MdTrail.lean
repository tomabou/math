import NR15.Root.MdShipment
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Migrate
open NR15.Laurel

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Branched.Refill NR53.Repair.Actual
open NR15.Cedar NR15.Vote
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l t b o : ℕ} [NeZero n]
  {x y : Refill.File F} {i j a : Fin n} {c : F}
  {θ : Bool} {α : Spin.Structure (Fin n)} {π p s : Fin n → ℤ}
  {P : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H : Form F (Fin n → F)} {σ : Spin.Session F (Fin n)}
  {Z Δ : Set (Fin n)} {I : Set ℕ} {u v : Mem F}

open NR53.Replace.Adaptive
local notation "same" => Function.Embedding.refl (Fin n)

structure Aligned (n : ℕ) [NeZero n] (x y : Refill.File F) (k t : ℕ) : Prop where
  support : arm n x k = arm n y t
  pin : (x.flags k).1 = (y.flags t).1
  col : ∀ i : Fin n, x.vectors k i.val = y.vectors t i.val
  time : (x.flags k).2.2.2.1 = (y.flags t).2.2.2.1
  base : (x.flags k).2.2.1 = (y.flags t).2.2.1

theorem Aligned.agrees (v : Aligned n x y k t) : Vote.Match x y (same) k t := by
  refine ⟨fun i => (Set.ext_iff.mp v.support i).symm,fun i _ => ⟨i,rfl⟩,fun i => ?_,v.time⟩
  rw [v.pin];rfl

structure Trail (x y : Refill.File F) (σ : Spin.Session F (Fin n))
    (Z : Set (Fin n)) (k t : ℕ) : Prop where
  sync : Vote.Sync x y (same) Z k t
  cancel : ∀ ⦃v : Mem F⦄, Fits Z v →
    Fits Z ((Refill.tag x n).product k v) ∧
    ∀ i : Fin n, σ.inverseAt t ((Refill.tag x n).product k v) i.val = v i.val

theorem Trail.start (f : ∀ i ∈ Z, x.table.2 i.val = y.table.2 i.val) :
    Trail x y σ Z 0 0 :=
  ⟨Vote.Sync.start (fun _ _ v => v) f,fun _ w => ⟨w,fun _ => rfl⟩⟩

theorem Trail.left (h : Trail x y σ Z k t) (d : k < x.count)
    (m : Law n x k) (z : Disjoint (arm n x k) Z) :
    Trail x y σ Z (k+1) t := by
  refine ⟨h.sync.left d (fun i a b => Set.disjoint_left.mp z b a),?_⟩
  intro v w
  have e := untouched d m z w
  have a : Fits Z (gate n x k v) := ⟨carry w.1,fun i t => (e i).trans (w.2 i t)⟩
  obtain ⟨p,q⟩ := h.cancel a
  exact ⟨p,fun i => (q i).trans (e i)⟩

theorem Trail.right (h : Trail x y σ Z k t) (d : t < y.count) (r : Run y y σ)
    (z : Disjoint (arm n y t) Z) : Trail x y σ Z k (t+1) := by
  refine ⟨h.sync.right d (fun i a b => Set.disjoint_left.mp z b a),?_⟩
  intro v w
  obtain ⟨p,q⟩ := h.cancel w
  refine ⟨p,fun i => ?_⟩
  have l := Set.disjoint_left.mp z (r.fresh t d).inside
  rw [redress (d.trans_eq r.length.symm),q i,r.here d,q _,w.2 _ l,zero_mul,add_zero]

theorem Trail.both (h : Trail x y σ Z k t) (d : k < x.count) (f : t < y.count)
    (r : Run y y σ) (m : Law n x k) (z : arm n x k ⊆ Z)
    (s : Aligned n x y k t) : Trail x y σ Z (k+1) (t+1) := by
  refine ⟨h.sync.step d f s.agrees,?_⟩
  intro v w
  obtain ⟨p,j⟩ := h.cancel (entered d m z w)
  refine ⟨p,fun i => ?_⟩
  change σ.inverseAt (t+1) ((Refill.tag x n).product k (gate n x k v)) i.val = _
  rw [redress (f.trans_eq r.length.symm),j i,r.here f,j _,r.chip f i]
  rw [← (r.fresh t f).pin,← s.pin,← s.col i,gate_self d m,action d]
  ring

def Returns (x : Refill.File F) (σ : Spin.Session F (Fin n)) (k t : ℕ) :=
  ∃ c : F, c ≠ 0 ∧ ∀ i, σ.input t i =
    if Selected x n k i then c * (Refill.tag x n).past k i else 0

theorem scale (r : Run y y σ) (d : k < x.count) (f : t < y.count)
    (h : Trail x y σ (arm n x k) k t) (l : Law n x k) (p : Returns x σ k t) :
    ∃ c : F, c ≠ 0 ∧ ∀ i : Fin n, trial σ t i.val = c * x.vectors k i.val := by
  obtain ⟨c,g,a⟩ := p
  obtain ⟨p,w⟩ := h.cancel (proper d l)
  have m : data σ.arg t = c • (Refill.tag x n).product k (orig n x k) := by
    funext j
    rw [Pi.smul_apply,smul_eq_mul]
    by_cases e : j < n
    · let i : Fin n := ⟨j,e⟩
      have b := a i
      rw [Session.input,r.axes,appeal d] at b
      rw [show j = i.val from rfl,b]
      split
      · rfl
      next l => rw [p.2 i l,mul_zero]
    rw [p.1 j (le_of_not_gt e),mul_zero]
    simp [data,rectangle,tab,r.dim,r.length,f,e]
  refine ⟨c,g,fun i => ?_⟩
  rw [trial,m,map_smul,Pi.smul_apply,smul_eq_mul,w i,entry d]

theorem progress (r : Run y y σ) (d : k < x.count) (f : t < y.count)
    (h : Trail x y σ (arm n x k) k t) (a : Law n x k)
    (area : arm n x k = arm n y t)
    (time : (x.flags k).2.2.2.1 = (y.flags t).2.2.2.1)
    (target : (x.flags k).2.2.1 = (y.flags t).2.2.1)
    (w : ∀ i ∈ arm n x k, σ.charge 0 i = y.table.2 i.val)
    (g : Wins x n k ∧ Narrow x n k)
    (p : Returns x σ k t) : Aligned n x y k t := by
  have b := r.fresh t f
  have z := b.inside
  rw [← area] at z
  have m := h.sync
  have v (i) (s : i ∈ arm n x k) : x.price n k i = y.price n t i := m.price _ s
  have r₀ (i) (s : i ∈ arm n x k) : σ.charge t i = x.price n k i :=
    (r.worth f.le (w i s)).trans (v i s).symm
  have e : x.price n k (pivot n y t) = x.price n k (pivot n x k) := by
    rw [v _ z,b.base,a.base,target]
  obtain ⟨c,q,j⟩ := scale r d f h a p
  have nz : x.vectors k (pivot n y t).val ≠ 0 := by
    intro g
    have w := b.one
    rw [r.ballot f,Replace.ratio,j,g,mul_zero] at w
    simp at w
  have l (i : Fin n) (s : i ∈ arm n x k) :
      y.vectors t i.val = c * x.vectors k i.val / (c * x.vectors k (pivot n y t).val) := by
    rw [r.ballot f,Replace.ratio,j,j]
    by_cases l : x.vectors k i.val = 0
    · simp [l]
    apply ite_eq_left
    have w₀ (i : Fin n) : (plan σ.arg t).2.1 i.val = σ.charge t i := by
      rw [Session.charge,r.axes]
      rfl
    have t₀ : (plan σ.arg t).2.2.2.1 = (x.flags k).2.2.2.1 :=
      (r.span t f).trans time.symm
    have p := a.ge i l
    have u := g.2 _ a.pin _ s l
    simp [Replace.window,w₀,r₀ i s,r₀ _ z,t₀,e,p,u]
  have B := (m.high z a.inside).mp (g.1 _ a.pin _ z e nz)
  have g₀ : Selected y n t (pivot n x k) := by
    change pivot n x k ∈ arm n y t
    rw [← area]
    exact a.inside
  have g₁ : y.price n t (pivot n x k) = y.price n t (pivot n y t) := by
    rw [← v _ a.inside,← v _ z,e]
  have g₂ : y.vectors t (pivot n x k).val ≠ 0 := by
    rw [l _ a.inside,a.one,mul_one]
    exact div_ne_zero q (mul_ne_zero q nz)
  have D := r.tier.wins t f _ b.pin _ g₀ g₁ g₂
  have E : pivot n x k = pivot n y t := Vote.High.antisymm r.tier f.le D B
  refine ⟨area,a.pin.trans ((congrArg Fin.val E).trans b.pin.symm),fun i => ?_,time,target⟩
  by_cases w₀ : i ∈ arm n x k
  · rw [l i w₀,← E,a.one,mul_one,mul_comm c, mul_div_cancel_right₀ _ q]
  rw [a.off i w₀,b.off i (by rw [← area]; exact w₀)]

end NR15.Root.Migrate
