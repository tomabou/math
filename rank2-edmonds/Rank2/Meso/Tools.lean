import Rank2.Meso.Shift
import Rank2.Forest.Bands
import Rank2.Forest.ThinSpeed
import Rank2.Merge.Displace

/-! Uniform product and elimination charges for the movement strips. One axis may be long, including the contracted axis. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Meso
open Matrix Run Code Pencil Polynomial

open Forest Internal Transfer

namespace Strip

variable {d n p m s h w M N B G c t : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
  {σ : Fin s ↪ Fin m} {ε D : ℝ} {P : ℕ[X]}
  {L : Matrix (Fin n) (Line s) K} {E : Matrix (Line m) (Line s) K}
  {R : Matrix (Line s) (Fin p) K} {T : Mid s K} {α : Fin s → K}

open Stripe OAI.LinearAlgebra.MatrixExponent

/-- Products in all directions, at strip cost. -/
theorem products (hε : 0 < ε) :
    ∃ (C : ℕ) (D : ℝ), 0 < D ∧
      ∀ N M : ℕ, 0 < N → N ≤ M →
      ∃ t, Full N N M t (C*N+M+1) ∧ (t:ℝ) ≤ D*M*(N:ℝ)^(5/4+ε) := by
  have hg : Growth 1 1 (9/4+ε) := by
    apply growth <;> norm_num [Rectangle.U,Rectangle.benchmark] <;> linarith
  obtain ⟨C,hC,hf⟩ := hg
  refine ⟨C,154*C,by positivity,?_⟩
  intro N M hn hm
  obtain ⟨t,ht,hw⟩ := hf N hn
  rw [side_one] at ht
  refine ⟨_,ht.dynamic hn M,?_⟩
  have hl : (steps N M:ℝ)*N ≤ 2*M := by
    exact_mod_cast ((steps_bound N M).trans (show M+N ≤ 2*M by omega))
  rw [show 9/4+ε = 1+(5/4+ε) by ring,
    Real.rpow_add (by positivity),Real.rpow_one] at hw
  push_cast
  calc
    _ ≤ 77*(steps N M:ℝ)*(C*((N:ℝ)*(N:ℝ)^(5/4+ε))) := by gcongr
    _ = 77*(steps N M*(N:ℝ))*C*(N:ℝ)^(5/4+ε) := by ring
    _ ≤ 77*(2*M:ℝ)*C*(N:ℝ)^(5/4+ε) := by gcongr
    _ = _ := by ring

structure Tools (m n p s : ℕ) where
  square : MM.Product (Line s) (Line s) (Line s)
  left : MM.Product (Fin n) (Line s) (Line s)
  core : MM.Product (Line m) (Line s) (Line s)
  right : MM.Product (Line s) (Line s) (Fin p)
  den : Elim.Solve (Line s) (Line s)
  row : Elim.Solve (Line s) (Fin p)

structure Ready (a : Tools m n p s) (M N w B G : ℕ) : Prop where
  pos : 0 < N
  le : N ≤ M
  width : Fintype.card (Line s) ≤ N
  large : Fintype.card (Line m) ≤ M
  west : Fintype.card (Fin n) ≤ M
  east : Fintype.card (Fin p) ≤ M
  square : MM.Valid a.square w B
  left : MM.Valid a.left w B
  core : MM.Valid a.core w B
  right : MM.Valid a.right w B
  den : Elim.Gauss a.den w (4*(2*N)) G
  row : Elim.Gauss a.row w (4*(2*N)) G

def Supply (ε : ℝ) :=
  ∃ (c f : ℕ) (D : ℝ), 0 < D ∧ ∀ m n p s M N : ℕ,
    0 < N → N ≤ M → Fintype.card (Line s) ≤ N → Fintype.card (Line m) ≤ M →
    Fintype.card (Fin n) ≤ M → Fintype.card (Fin p) ≤ M →
    ∃ (a : Tools m n p s) (w : ℕ), Ready a M N w (c*N+M+1) (f*(8*N)) ∧
      (w:ℝ) ≤ D*M*(N:ℝ)^(5/4+ε)

theorem gauss {I J : Type} [Fintype I] [Fintype J] {p : Elim.Solve I J}
    (hp : Elim.Gauss p w (8*N) G) (h : w ≤ t) : Elim.Gauss p t (4*(2*N)) G := by
  rw [show 4*(2*N) = 8*N by omega]
  intro K _ _ g h₀ A hA
  obtain ⟨r,Q,hq,hv⟩ := hp K g h₀ A hA
  exact ⟨r,Q,hq.weaken h le_rfl,hv⟩

theorem available (hε : 0 < ε) : Supply ε := by
  obtain ⟨C,A,hA,hp⟩ := products hε
  have hh := Thin.speed (s := 9/4+ε) (by linarith)
    (Elim.speed_of_square (by linarith) (MM.square hε))
  rw [show 9/4+ε-1 = 5/4+ε by ring] at hh
  obtain ⟨F,D,hD,hg⟩ := hh
  refine ⟨C,F,A+4*D,by positivity,?_⟩
  intro m n p s M N hn hl hs hm hi hj
  have hw := hs.trans hl
  obtain ⟨t,hf,ht⟩ := hp N M hn hl
  obtain ⟨u,hu⟩ := hf.dmb _ _ _ hw hs hs
  obtain ⟨v,hv⟩ := hf.dmb _ _ _ hi hs hs
  obtain ⟨x,hx⟩ := hf.dmb _ _ _ hm hs hs
  obtain ⟨y,hy⟩ := hf.mbd _ _ _ hs hs hj
  obtain ⟨a,r,ha,hr⟩ := hg N hn (Line s) (Line s) hs
  obtain ⟨b,k,hb,hk⟩ := hg N hn (Line s) (Fin p) hs
  refine ⟨⟨u,v,x,y,a,b⟩,t+r+k,⟨hn,hl,hs,hm,hi,hj,hu.weaken (by omega) le_rfl,
    hv.weaken (by omega) le_rfl,hx.weaken (by omega) le_rfl,hy.weaken (by omega) le_rfl,
    gauss ha (by omega),gauss hb (by omega)⟩,?_⟩
  have hu' : (r:ℝ) ≤ D*(M+M:ℝ)*(N:ℝ)^(5/4+ε) := hr.trans (by gcongr)
  have hv' : (k:ℝ) ≤ D*(M+M:ℝ)*(N:ℝ)^(5/4+ε) := hk.trans (by gcongr)
  push_cast
  linarith only [ht,hu',hv']

end Strip
end Rank2.Meso
