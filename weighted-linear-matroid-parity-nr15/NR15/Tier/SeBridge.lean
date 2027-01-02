import NR15.Tier.SdBoard

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil

open Matrix Finset Skew Skew.Hubs Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Phys.Reader.Collect.ByOwner Branched Branched.Refill
open Ordinary Phase NR53.Repair.Actual.Forest
open Postorder Postorder.Split Contacts.Remap Observed
open Substitute.Pool Phys.Uncut Phys.Uncut.Timeline.Track
open NR15 NR15.Radius
variable {F : Type} [Field F] [DecidableEq F] {r p h n m l o j d W : ℕ}
  {T : Selection r} {book : Layout p T n}
  {C K G D : Matrix (Fin n) (Fin n) F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)} {g : Fin n → Fin n}
  {z : Cabinet F} {x y : Tableau F} {κ κ' : Replace.Packet F}
  {O : Form F (Fin n → F)}
  {α β γ : Spin.Structure (Fin n)} {π P Q : Fin n → ℤ}
  {side : Fin n → Bool} {Y : FamilyOut F (Fin n)}
  {A A₀ A₁ B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {heads labels : Mem ℕ} {i k : Fin n}
variable [NeZero n] {w : Review.Data F} {solver : Sparse.Input F → Sparse.Stage F}
  {issuer : Issuer F} {op : Sparse.Diagonal F}

open NR15.Small.Screen.Dual.Terminal NR15.Small.Screen.Dual.Forecast.Sprint
open NR15.Reel NR15.Log NR15.Shoal
open NR53.Phys.Reader.Collect.Balance

variable {ι : Type*} {δ : ℝ} {u : ι → Review.Data F}
  {a₀ b₀ h₀ n₀ t₀ k₀ W₀ : ι → ℕ}
  {T₀ : ι → ℝ}

variable {root f : Fin n → Fin n} {σ π₀ : Fin n → ℤ} {X : Set (Fin n)}
  {mates : Mem ℕ} {b c : Bool}

variable {a : Fin n → Fin n} {p₀ : Fin n → ℤ} {L : Set (Fin n)}
  {u : Fin n → Fin n → F} {h₁ : Fin n → Pile F} {μ : Mem Bool}

variable {J : Matrix (Fin n) (Fin n) F} {fees inc : Mem ℤ}

variable {file : Refill.File F} {pin : Fin n → Fin n}
  {G₀ : Fin n → FamilyOut F (Fin n)} {R : ℕ} {Z : Grid F} {out : Rescan.Renew.Raise.Done F}

variable {J₀ : Matrix (Fin n) (Fin n) F}
open Branched.Rescan.Renew

variable {D₀ D₁ : Matrix (Fin n) (Fin n) F} {Y₀ Y₁ : FamilyOut F (Fin n)} {W' : (Fin n → F) →ₗ[F] (Fin n → F)}

theorem guided (v : BasisMove book G) (e : Branched.Aligned book α)
    (a : Built b α π P σ Y A) (q : Keyed α g) : Internal g G := by
  intro i j h
  rcases v.group _ _ h with rfl | ⟨k,b,c,rfl,rfl⟩
  · rfl
  let x := book.leg (k,b)
  have y : x ∈ α.zone := by rw [e.zone];exact ⟨_,rfl⟩
  have f : α.together x x := (q x y x).mpr rfl
  have t := same_end e a k x
  change α.together x (book.leg (k,b)) at f
  apply q.local
  cases b <;> cases c
  · exact f
  · exact t.mp f
  · exact t.mpr f
  exact f

theorem merged (j : Joined book α β P Q (Branched.signs side) π B A₁ G D₁ O κ op)
    (y : Retie.Between side π₀ P (mat A) (mat B) D₀) :
    Retie.Between side π₀ Q (Gauge.relabel (mat A) G) (mat A₁) (D₁ * D₀) := by
  have t := j.between
  refine ⟨t.unit.mul y.unit,t.pull.comp ?_,t.keep.comp y.keep,?_⟩
  · exact fun x => y.pull _
  intro i k v
  obtain ⟨m,u,w⟩ := mul_trace v
  exact (t.shade i m u).trans (y.shade m k w)

theorem confinement (v : Confined A X) (h : i ∉ X) : mat A (axis F i) = axis F i := by
  change (vac (A 1))⁻¹ • firstVec (A (basisElt F i)) = _
  rw [v.one,v.keep h,map_one,inv_one,one_smul,basisElt,first_atom]

theorem source_row (v : Block X G) (h : i ∉ X) : Gᵀ *ᵥ axis F i = axis F i := by
  ext j
  rw [show (Gᵀ *ᵥ axis F i) j = G i j from dot_axis (Gᵀ j) i,
    v.outer (.inl h),Matrix.one_apply]
  simp [axis,Pi.single_apply,eq_comm]

theorem source_active (v : Block X G) (h : i ∈ X) : Phys.Within X (Gᵀ *ᵥ axis F i) := by
  intro j t
  rw [show (Gᵀ *ᵥ axis F i) j = G i j from dot_axis (Gᵀ j) i] at t
  rcases v.side t with rfl|s
  · exact h
  exact s.2

theorem target_row (v : Block X G) (a : Confined A X) (b : Confined B X)
    (p : Pulls D (mat B) (Gauge.relabel (mat A) G)) (h : i ∉ X) :
    Dᵀ *ᵥ axis F i = axis F i := by
  have s := p (axis F i)
  change Dᵀ *ᵥ mat B (axis F i) = mat A (Gᵀ *ᵥ axis F i) at s
  rwa [confinement b h,source_row v h,confinement a h] at s

theorem along_basis {v : Fin n → F} (e : ∀ i ∈ X, M (axis F i) = N (axis F i))
    (w : Phys.Within X v) : M v = N v := by
  rw [← Phys.columns v,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  by_cases h : v i = 0
  · simp [h]
  rw [map_smul,map_smul,e _ (w _ h)]

theorem stretch_rows (v : Region X root f g) (a : Confined A X) (b : Confined B X)
    (q : ∀ i ∈ X, mat A (axis F i) = M (axis F i))
    (y : LocalMap g M) (t : Block X G)
    (p : Pulls D (mat B) (Gauge.relabel (mat A) G)) :
    ∃ N, Pulls D N (Gauge.relabel M G) ∧
      (∀ i ∈ X, N (axis F i) = mat B (axis F i)) ∧
      ∀ i ∉ X, N (axis F i) = M (axis F i) := by
  let N := mat B + (M - mat A)
  have h (i) (e : i ∈ X) : N (axis F i) = mat B (axis F i) := by simp [N,q _ e]
  have l (i) (e : i ∉ X) : N (axis F i) = M (axis F i) := by
    simp [N,confinement b e,confinement a e]
  have s (i) : Dᵀ *ᵥ N (axis F i) = M (Gᵀ *ᵥ axis F i) := by
    by_cases z : i ∈ X
    · rw [h _ z,p]
      exact along_basis q (source_active t z)
    rw [l _ z,source_row t z]
    have w : Phys.Within Xᶜ (M (axis F i)) := by
      intro j x r
      exact z ((v.groups _).mpr ((y i j x) ▸ (v.groups _).mp r))
    exact along_basis (M:=Matrix.toLin' Dᵀ) (N:=LinearMap.id) (fun _ w => target_row t a b p w) w
  refine ⟨N,?_,h,l⟩
  intro v
  exact along_basis (M:=(Matrix.toLin' Dᵀ).comp N) (N:=Gauge.relabel M G)
    (X:=Set.univ) (fun i _ => s i) (v:=v) (fun _ _ => trivial)

end NR53.Repair.Actual.Middle.Veil
