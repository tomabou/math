import FastLDMI.Response.Line

/-! # The returned row determines a replay instruction -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Response
open Polar Arbor Unroll Replay
noncomputable section
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {D C : Finset V} {e : U → V}
  {p : V → K} {N L : Matrix V V K} {P : Input V K} {s : Event V K}
  {q : V → ℤ} {g : Action V K}

def crop (C : Finset V) (x : V → K) := fun i => if i ∈ C then x i else 0

def Answer (P : Input V K) (D : Finset V) (s : Event V K) (L : Matrix V V K)
    (p : V → K) := ∃ z a, Border P.mat (s.scope ∩ D) (L s.hub) z a ∧ (z ≠ 0 ∨ a ≠ 0) ∧
      p = crop s.scope (Odd.response P.mat (s.scope ∩ D) (L s.hub) z a)

theorem restrict_row (l : Borderless (fun i => i ∈ C) N) (h : IsUnit N.det)
    (w : Lists C e) (b : Supp C p) :
    (p ᵥ* N⁻¹) ∘ e = (N.submatrix e e)⁻¹ᵀ *ᵥ (p ∘ e) := by
  rw [l.sub_inv w h,mulVec_transpose]
  ext i
  exact (w.sum (fun j => p j * N⁻¹ j (e i))
    (fun j v => by dsimp only; rw [b _ v,zero_mul])).symm

theorem row_support (l : Borderless (fun i => i ∈ C) N)
    (b : Supp C p) : Supp C (p ᵥ* N⁻¹) := by
  intro i h
  apply Finset.sum_eq_zero
  intro j _
  by_contra t
  obtain ⟨u,v⟩ := mul_ne_zero_iff.mp t
  exact h ((l.inv v).mp (by_contra fun a => u (b _ a)))

theorem row_ne (h : IsUnit N.det) (v : p ≠ 0) : p ᵥ* N⁻¹ ≠ 0 := by
  intro t
  apply v
  have u := congrArg (· ᵥ* N) t
  simpa only [vecMul_vecMul,nonsing_inv_mul _ h,vecMul_one,zero_vecMul] using u

namespace Answer
variable (a : Answer P D s L p)
include a

theorem support : Supp s.scope p := by
  obtain ⟨z,b,_,_,rfl⟩ := a
  exact fun i v => if_neg v

theorem local_form (w : Lists s.scope e) {i : U} (v : e i = s.hub) :
    ∃ z b, Border (P.mat.submatrix e e) (partOf e D) (L.submatrix e e i) z b ∧
      (z ≠ 0 ∨ b ≠ 0) ∧
      p ∘ e = Odd.response (P.mat.submatrix e e) (partOf e D) (L.submatrix e e i) z b := by
  obtain ⟨z,b,u,n,rfl⟩ := a
  have t : L.submatrix e e i = L s.hub ∘ e := by ext; simp [v]
  rw [t]
  refine ⟨_,_,w.local_border u,w.nonzero u.supp n,?_⟩
  rw [← w.response u]
  ext j; exact if_pos (w.mem j)

theorem nonzero (h : s.hub ∈ s.scope) (l : IsUnit L.det)
    (v : Borderless (fun i => i ∈ s.scope) L) : p ≠ 0 := by
  let w : Lists s.scope (Subtype.val : s.scope → V) := Span.subtype _
  obtain ⟨z,b,u,n,t⟩ := a.local_form w (i:=⟨_,h⟩) rfl
  intro e
  apply responds (v.unit w l) u n
  rw [← t,e]; rfl

theorem correct (u : IsUnit N.det) (l : Borderless (fun i => i ∈ s.scope) N)
    (m : Pivots q (p ᵥ* N⁻¹) g.hub) (r : g.row = divided g.hub (p ᵥ* N⁻¹)) :
    Correct P D s g L N q := by
  have b := row_support l a.support
  refine ⟨by by_contra t; exact m.1 (b _ t),?_,?_⟩
  · intro i t
    by_contra h
    exact t (by simp [r,divided,b i h])
  intro U _ _ e w i j k t
  obtain ⟨z,c,f,h,v⟩ := a.local_form w k
  refine ⟨z,c,f,h,?_⟩
  dsimp only [covector]
  rw [← Odd.response_eq,← v,← restrict_row l u w a.support]
  rw [← t] at m r
  exact ⟨⟨m.1,fun i b => m.2 _ b⟩,by rw [r]; rfl⟩

end Answer
end
end FastLDMI.Response
