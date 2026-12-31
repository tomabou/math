import NR53.BookJumpMask
import NR53.BookEdges

/-! A successful two-gate test needs a nonzero entry on an actual port. With at most two possible neighboring rows there cannot be three such columns. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Matrix Wedge Skew Skew.Hubs
variable {I U H : Type} [Fintype I] [DecidableEq I] {A : Matrix I I F} {f z : I → F}
  {D : Skew.Family F I U} {R : Hubs D H} {T : Finset U} {S : Set H} {k : H}

section

omit [DecidableEq F] in
theorem pairing (h : Test A f z 0) :
    ∃ g : Equiv.Perm (Option (Option I)),
      ∀ i, border (border A f) (cons 0 z) (g i) i ≠ 0 := by
  rw [Test,regular_iff,isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at h
  exact Spin.permutation h

omit [DecidableEq F] in
theorem served (h : Test A f z 0) : ∃ i, z i ≠ 0 := by
  obtain ⟨g,u⟩ := pairing h
  specialize u none
  rcases e : g none with _|_|i <;> rw [e] at u
  · exact (u rfl).elim
  · exact (u (show -(0:F) = 0 by simp)).elim
  · exact ⟨i,fun t => u (show -z i = 0 by rw [t,neg_zero])⟩

omit [DecidableEq F] in
theorem limited {j i k l : I} (h : Test A f z 0)
    (a : ∀ u ≠ j, ∀ v ≠ j, A u v = 0)
    (b : (∀ u ≠ j, f u = 0) ∨ (∀ u ≠ j, A j u = 0))
    (t : i ≠ j) (r : k ≠ j) (s : l ≠ j)
    (p : i ≠ k) (q : i ≠ l) (w : k ≠ l) : False := by
  obtain ⟨g,u⟩ := pairing h
  let x (m : I) := g (some (some m))
  have v : Function.Injective x :=
    fun _ _ e => Option.some.inj (Option.some.inj (g.injective e))
  have y : ∃ m, ∀ a ≠ j, x a = none ∨ x a = some m := by
    rcases b with b|b
    · refine ⟨some j,fun n e => ?_⟩
      specialize u (some (some n))
      rcases l : x n with _|_|m
      · exact .inl rfl
      · rw [show g _ = _ from l] at u; exact (u (b n e)).elim
      · by_cases r : m = j
        · subst m; exact .inr rfl
        rw [show g _ = _ from l] at u; exact (u (a _ r _ e)).elim
    · refine ⟨none,fun n e => ?_⟩
      specialize u (some (some n))
      rcases l : x n with _|_|m
      · exact .inl rfl
      · exact .inr rfl
      · rw [show g _ = _ from l] at u
        by_cases z : m = j
        · subst m; exact (u (b n e)).elim
        exact (u (a _ z _ e)).elim
  obtain ⟨m,c⟩ := y
  have d := mt (@v i k) p
  have e := mt (@v i l) q
  have o := mt (@v k l) w
  rcases c i t with hi|hi <;> rcases c k r with hk|hk <;>
    rcases c l s with hl|hl <;> first | exact d (hi.trans hk.symm) | exact e (hi.trans hl.symm) |
      exact o (hk.trans hl.symm)

end

/-! If the query vanishes on the older component, a selected direction there is necessarily a row. This is the two-versus-three count at a layer of pure column pairs. -/
section

structure ColumnLayer (R : Hubs D H) (S : Set H) (k : H) (σ : I → ℤ) (f z : I → F) : Prop where
  signs : ∀ i, R.ofAxis i ∈ S → σ i = 1 ∨ σ i = -1
  shade : ∀ i, R.ofAxis i ∈ S → R.ofAxis i ≠ k → σ i = -1
  cross : ∀ i, R.ofAxis i ∈ S → ∀ j, R.ofAxis j ∈ S → σ i = σ j → D.B i j = 0
  side : ∀ i, R.ofAxis i ∈ S → σ i ≠ σ (R.hub k) → f i = 0
  fresh : ∀ i, R.ofAxis i = k → z i = 0

namespace ColumnLayer
variable {σ : I → ℤ} (c : ColumnLayer R S k σ f z)
    (t : Wedge.confined R S T) (h : (R.inputRow f).success z T)
include c h

omit [DecidableEq F] in
theorem new_tip [Fintype U] : ∃ u : ↥T, R.tag u.val ≠ k := by
  classical
  obtain ⟨i,v⟩ := served (A:=D.B.submatrix (R.port T) (R.port T))
    (f:=f ∘ R.port T) (z:=z ∘ R.port T) h
  exact ⟨i.1,fun e => v (c.fresh _ ((R.port_tag T i).trans e))⟩

include t

omit [DecidableEq F] in
theorem row [Fintype U] (u : ↥T) (g : R.tag u.val = k) :
    σ (R.tip u.val) = 1 := by
  classical
  have inj : Function.Injective (R.port T) := h.inj
  have l (i : Ports T) : R.ofAxis (R.port T i) ∈ S := by
    rw [R.port_tag]; exact t _ i.1.property
  let j : Ports T := (u,true)
  have p : R.port T j = R.hub k := congrArg R.hub g
  by_contra m
  have b (i : Ports T) (v : i ≠ j) : σ (R.port T i) = -1 := by
    by_cases e : R.tag i.1.val = k
    · have o : i.1 = u := congrArg Prod.fst
        (inj (a₁:=(i.1,true)) (a₂:=j) ((congrArg R.hub e).trans p.symm))
      obtain ⟨y,(_|_)⟩ := i <;> dsimp only at o <;> subst y
      · exact (c.signs _ (l (u,false))).resolve_left m
      · exact (v rfl).elim
    exact c.shade _ (l _) (by rw [R.port_tag];exact e)
  obtain ⟨x,d⟩ := c.new_tip h
  have ne : x ≠ u := fun e => d (e ▸ g)
  apply limited (j:=j) (i:=(u,false)) (k:=(x,false)) (l:=(x,true))
    (A:=D.B.submatrix (R.port T) (R.port T)) (f:=f ∘ R.port T) (z:=z ∘ R.port T) h
  · intro a y w v
    exact c.cross _ (l _) _ (l _) ((b _ y).trans (b _ v).symm)
  · by_cases y : σ (R.port T j) = -1
    · exact .inr (fun i a => c.cross _ (l _) _ (l _) (y.trans (b _ a).symm))
    left
    intro i a
    exact c.side _ (l _) (by rw [← p,b _ a]; exact Ne.symm y)
  · simp [j]
  · simp [j,ne]
  · simp [j,ne]
  · simp [Ne.symm ne]
  · simp
  · simp

end ColumnLayer

end

end Book

end NR53.Recovery
