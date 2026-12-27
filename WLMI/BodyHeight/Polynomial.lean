import WLMI.BodyHeight.Index

/-! # Fixed levels suffice independently of any field arithmetic -/
noncomputable section
namespace WLMI.BodyHeight
open Setup Twin History WeightBits
variable {p : Compiler} {D : ℕ}

/-- A compositional sufficient condition on the generated code. -/
def TameCode (p : Compiler) : Prop :=
  ∃ d, ∀ r n (w : Fin n → ℚ), Tame w (width p r n) d (p.run (r,n)).1.2

theorem TameCode.levels (h : TameCode p) : BoundedLevels p := by
  obtain ⟨d,hd⟩ := h
  exact ⟨d,fun r n _ _ w _ => (hd r n w).classified⟩

theorem Nonfield.mono {j : Journal V} {a b : ℕ} (h : Nonfield j a) (hb : a ≤ b) :
    Nonfield j b := by
  obtain ⟨D,hD,he,hr,ho⟩ := h
  exact ⟨D,hD,he.trans (Nat.pow_le_pow_right (by decide) hb),fun e h =>
    ⟨(hr e h).1.mono hb,(hr e h).2.mono hb⟩,ho.mono hb⟩

def ShortNonfield (p : Compiler) : Prop :=
  ∃ M e : ℕ, ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
    Nonfield (body p (input A B w) ξ) (M * (inputBits A B w)^e)

theorem levels_only (hs : ∃ M e : ℕ, ∀ r n, SetupPeak p r n (M*(1+r+n)^e))
    (ht : ∀ r n (A B : Tab ℚ r n) (w : Fin n → ℚ) (ξ : Tape p r n),
      (run p (input A B w) ξ).2 ≤ D * max 1 n * (max 1 r)^3)
    (hl : BoundedLevels p) : ShortNonfield p := by
  obtain ⟨d,hd⟩ := hl
  obtain ⟨N,f,hcode⟩ := hs
  let F := 1 + 3*D + N + 4
  refine ⟨F^(d+2),(f+4)*(d+2),?_⟩
  intro r n A B w ξ
  let b := inputBits A B w
  let t := (trace p A B w ξ).length
  let m := N*(1+r+n)^f
  have hb : 1 ≤ b := by unfold b inputBits; omega
  have ht' : t ≤ D*b^4 := (Nat.le_add_left ..).trans ((record_count p (input A B w) ξ).trans
    ((ht r n A B w ξ).trans (worst_le A B w D)))
  have hx : 1+r+n ≤ b := by unfold b inputBits; omega
  have h₀ : 1 ≤ b^(f+4) := Nat.one_le_pow _ _ hb
  have h₁ : weightBits w ≤ b^(f+4) :=
    (show weightBits w ≤ b by unfold b inputBits; omega).trans
      (Nat.le_self_pow (by omega) _)
  have h₂ := ht'.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_right hb (Nat.le_add_left 4 f)))
  have h₃ : m ≤ N*b^(f+4) := Nat.mul_le_mul_left N
    ((Nat.pow_le_pow_left hx _).trans (Nat.pow_le_pow_right hb (Nat.le_add_right ..)))
  have h₄ : radius w m t ≤ F*b^(f+4) := by
    unfold radius F
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
    omega
  apply (nonfield (p:=p) (hcode r n).2.2 (hd r n A B w ξ)).mono
  have h₅ : 1 ≤ (radius w m t)^(d+1) := Nat.one_le_pow _ _ (by unfold radius; omega)
  apply (product_step (w:=w) (b:=m) (t:=t) h₅).trans
  rw [← pow_succ, pow_mul, ← Nat.mul_pow]
  exact Nat.pow_le_pow_left h₄ _

end WLMI.BodyHeight
