import NR53.MaskWedge
import NR53.Relift

/-! Local opening calculations. Every monomial of a product from
the children involves only axes in the branch and has even degree.
Contractions and the last, equal-price pivot change preserve this. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew Skew.Hubs Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D H} {p s : I → ℤ} {x y : Ext F (I → F)}
  {w b : ℤ} {j : I} {L : Set I}

omit [Fintype I] in
theorem OnAxes.product (a : OnAxes L x) (b : OnAxes L y) : OnAxes L (x*y) := by
  induction a with
  | unit => rwa [one_mul]
  | zero => rw [zero_mul]; exact .zero
  | add _ _ h v => rw [add_mul]; exact h.add v
  | scale c _ h => rw [smul_mul_assoc]; exact h.scale _
  | left e _ h => rw [mul_assoc]; exact .left e h

theorem OnAxes.shift (a : OnAxes L x) (v : j ∈ L) (f : I → F) :
    OnAxes L (push (rebase j f) x) := by
  induction a with
  | unit => rw [map_one]; exact .unit
  | zero => rw [map_zero]; exact .zero
  | add _ _ h b => rw [map_add]; exact h.add b
  | scale _ _ h => rw [map_smul]; exact h.scale _
  | @left x i e _ h =>
    rw [map_mul,basisElt,push_gen]
    change OnAxes L (gen F (axis F i + (f ⬝ᵥ axis F i - axis F i j) • axis F j) * _)
    rw [map_add,map_smul,add_mul,smul_mul_assoc]
    exact (OnAxes.left e h).add ((OnAxes.left v h).scale _)

variable {T : Set H}

theorem Mix.owned (a : Mix (virtuals R) T x)
    (m : ∀ i, R.ofAxis i ∈ T → i ∈ L) : OnAxes L x := by
  induction a with
  | empty => exact .unit
  | @take T k z t e u _ ih =>
    have b := ih (fun i h => m _ h.1)
    rcases u with rfl|⟨i,rfl,rfl⟩
    · rwa [one_mul]
    rw [bothEnds,mul_assoc]
    exact .left (m _ e) (.left (m _ (by rwa [R.own])) b)

theorem Mix.even_price (a : Mix (virtuals R) T x) (v : ∀ i, s i % 2 = 1) :
    ∃ b : ℤ, Exposure 0 s 0 b x x ∧ b % 2 = 0 := by
  induction a with
  | empty => exact ⟨_,.nil,rfl⟩
  | take _ u _ ih =>
    rcases u with rfl|⟨i,rfl,rfl⟩
    · rwa [one_mul]
    obtain ⟨b,y,m⟩ := ih
    have d := ((Exposure.atom (F := F) 0 s (R.tip i)).product
      (Exposure.atom 0 s (R.hub (R.tag i)))).product y
    have e := v (R.tip i)
    have f := v (R.hub (R.tag i))
    exact ⟨_,d.change (by simp) rfl,by omega⟩

end NR53.Wedge
