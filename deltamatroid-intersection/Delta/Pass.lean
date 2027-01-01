module

public import Delta.SquareLift

/-! Simulation of an entire branching plan along a nonempty group of
roots. After each zero test, all surviving coordinates follow the same
branch. The actual set of survivors may depend on the base-field input. -/
@[expose] public section

namespace Delta
namespace SplitField
open Matrix Finset View
noncomputable section

variable {W F K : Type*} [Field F] [Field K] {l : ℕ} {r : Rate}
    {v : Chart F K l} {Γ : View (W × Fin l) K} {Δ Θ : View W F}
    {S T : W → Finset (Fin l)} {P : View (W × Fin l) K → Prop} {n : ℕ}

def Reaches (Γ : View (W × Fin l) K) (Δ : View W F) (S : W → Finset (Fin l)) :=
  ∀ w, Δ.live w → ∀ i ∈ S w, Γ.live (w,i)

structure Tracks (v : Chart F K l) (Γ : View (W × Fin l) K) (Δ : View W F)
    (S : W → Finset (Fin l)) : Prop where
  live : Reaches Γ Δ S
  has : ∀ x, Γ.Has x → Access v Δ S x

theorem tracks_of (h : Reaches Γ Δ S)
    (g : ∀ x, Γ.data x → Access v Δ S x) : Tracks v Γ Δ S := by
  refine ⟨h,?_⟩
  rintro x ⟨y,rfl|rfl|e,p⟩
  · exact (zero _ _ _).congr fun w hw i hi => p _ (h w hw i hi)
  · exact (one _ _ _).congr fun w hw i hi => p _ (h w hw i hi)
  · exact (g _ e).congr fun w hw i hi => p _ (h w hw i hi)

theorem Tracks.branch (h : Tracks v Γ Δ S) (d : Δ ≤ Θ) (t : Restrict Θ S T)
    {p : W × Fin l → Prop} (hp : ∀ w, Θ.live w → ∀ i ∈ T w, p (w,i)) :
    Tracks v (Γ.cut p) Θ T := by
  apply tracks_of
  · exact fun w hw i hi => ⟨h.live w (d.1 w hw) i (t w hw hi),hp w hw i hi⟩
  · exact fun _ u => (h.has _ (Γ.read u)).cut d t

def Passed (v : Chart F K l) (S : W → Finset (Fin l)) (P : View (W × Fin l) K → Prop)
    (Δ : View W F) :=
  ∃ T, Active v Δ T ∧ Restrict Δ S T ∧ ∃ Λ, P Λ ∧ Reaches Λ Δ T

theorem run_pass (p : Plan r Γ n P) (m : Square F r) (st : Tracks v Γ Δ S)
    (act : Active v Δ S) : Plan raw Δ (overhead l*n) (Passed v S P) := by
  induction p generalizing Δ S with
  | done h => exact Plan.pure ⟨S,act,Restrict.refl _ _,_,h,st.live⟩
  | @op Γ _ n a b o ha hb _ ih =>
    rw [mul_add,mul_one]
    refine (arithmetic o (st.has _ ha) (st.has _ hb)).bind ?_
    intro Θ e u
    refine ih (tracks_of (fun w hw i hi => st.live w (e.1 w hw) i hi) ?_) (act.mono e)
    rintro x (rfl|hx)
    · exact u
    · exact (st.has _ (Γ.read hx)).mono e
  | @test Γ _ n a ha _ _ yes no =>
    rw [mul_add,mul_one]
    refine (decision act.1 (st.has _ ha)).bind ?_
    rintro Θ d (z|⟨T,hT,t,u⟩)
    · exact yes (st.branch d (Restrict.refl _ _) z) (act.mono d)
    · refine (no (st.branch d t u) hT).post ?_
      rintro Ξ e ⟨U,hU,u',h⟩
      exact ⟨U,hU,(t.mono e).trans u',h⟩
  | @square Γ _ n b hp hl A B ha hb _ ih =>
    rw [mul_add]
    refine (square m hp hl (M := A) (N := B)
      (fun i j => st.has _ (ha i j)) (fun i j => st.has _ (hb i j))).bind ?_
    intro Θ d h
    refine ih (tracks_of (fun w hw i hi => st.live w (d.1 w hw) i hi) ?_) (act.mono d)
    rintro x (⟨⟨i,j⟩,rfl⟩|hx)
    · exact h i j
    · exact (st.has _ (Γ.read hx)).mono d
  | weaken _ h ih => exact (ih st act).weaken (Nat.mul_le_mul_left _ h)

end
end SplitField
end Delta
