import NR53.OrielAxes

/-! The exterior input, its price and nonzero vacuum are certified by the same tagged readout. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin
variable {F : Type} [Field F] {n : ℕ}
  {p s q : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L : Set (Fin n)}
  {B C : Plate F n} {P Q : FamilyOut F (Fin n)}
  {a t : ℕ} {x y : Ext F (Fin n → F)} {w b : ℤ}
  {H : Type} {U V : H → FamilyOut F (Fin n)} {S : Set H}
open Phys Phys.Reader NR53.Branched.Refill
variable [DecidableEq F] {J : Type} {D : Skew.Family F (Fin n) J} {R : Hubs D H}
  {π : Fin n → ℤ} {f g : Fin n → Fin n}
  {G : Fin n → FamilyOut F (Fin n)} {α : Spin.Structure (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M : Matrix (Fin n) (Fin n) F} {d : File F} {o : ℕ}
open Recovery Groups Wedge.Recover Substitute.Pool
variable {Z : Finset (Fin n)} {m : ℕ} {c : Fin m → ℤ} {v : Recovery.Labels.Return F}
  {T : H → Tagged F (Fin n) (Fin m)} {A : Form F (Fin n → F)}
  {Δ : Set (Fin n)}

def Matched (P : FamilyOut F (Fin n)) (p : Fin n → ℤ) (A : Form F (Fin n → F))
    (Z : Finset (Fin n)) (x : Ext F (Fin n → F)) :=
  Wedge.Raw P (-(∑ i ∈ Z, p i)) x ∧ vac (A.C (term F (singles Z).reverse * x)) ≠ 0

theorem witnessed (b : Parallel P (Join (fun k => forget (T k)) S))
    (r : Groups.Result T S Z p s A c v) :
    ∃ x y, Use T S (chosen m v.2.2) (-(∑ i ∈ Z, p i)) (-(∑ i ∈ Z, s i)) x y ∧
      Matched P p A Z x := by
  obtain ⟨x,y,g,h⟩ := r.2
  refine ⟨x,y,g,(b _ _).mpr ⟨_,_,g.join⟩,?_⟩
  rw [singles_term]
  exact h

theorem Matched.reversal (v : Matched P p A Z x) :
    ∃ w b y, P w b x y ∧ w+weight p (singles Z) = 0 ∧
      vac (A.C (term F (singles Z).reverse * x)) ≠ 0 := by
  obtain ⟨b,y,w⟩ := v.1
  exact ⟨_,_,_,w,by rw [singles_weight,neg_add_cancel],v.2⟩

/-! Reuse the chosen set from the same output mask as the vacuum and weight certificates. -/
def Picked (P : FamilyOut F (Fin n)) (p : Fin n → ℤ) (A : Form F (Fin n → F))
    (Z : Finset (Fin n)) (Δ L : Set (Fin n))
    (A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)) :=
  ∃ w b x y, P w b x y ∧ w+weight p (singles Z) = 0 ∧
    vac (A.C (term F (singles Z).reverse * x)) ≠ 0 ∧ Chose Δ L A₀ x

theorem picked (b : Parallel P (Join (fun k => forget (T k)) S))
    (r : Groups.Result T S Z p s A c v)
    (t : ∀ w b x y, Use T S (chosen m v.2.2) w b x y → Chose Δ L A₀ x) :
    Picked P p A Z Δ L A₀ := by
  obtain ⟨x,y,e,f⟩ := witnessed b r
  obtain ⟨w,b,y',g,y₀,m⟩ := f.reversal
  exact ⟨_,_,_,_,g,y₀,m,t _ _ _ _ e⟩

end NR53.Branched.Rescan.Period
