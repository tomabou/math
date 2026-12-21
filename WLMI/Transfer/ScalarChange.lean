import WLMI.Spec

/-! # Invariance of independence and certificates under a field embedding -/
noncomputable section
namespace WLMI.Scalar
open Matrix Function
variable {K : Type u} {L : Type v} [Field K] [Field L] {r n : ℕ} (g : K →+* L)

def convert (D : Tab K r n) : Tab L r n := fun i j => g (D i j)
def convertInput (x : Input K r n) : Input L r n := (convert g x.1,convert g x.2.1,x.2.2)

theorem preserves {D : Tab K r n} (s : Finset (Fin n)) :
    Indep (convert g D) s ↔ Indep D s := by
  constructor
  · intro h
    apply Indep.test.mpr
    intro c hc i
    apply g.injective
    rw [map_zero]
    apply (Indep.test.mp h) (fun e => g (c e))
    intro j
    simpa [map_sum,convert] using congrArg g (hc j)
  intro h
  let A : Matrix (Fin r) s K := Matrix.of fun i j => D i j.val
  have hi : Injective A.toLin' := Matrix.mulVec_injective_iff.mpr h
  obtain ⟨f,hf⟩ := A.toLin'.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  obtain ⟨B,rfl⟩ := Matrix.toLin'.surjective f
  have he : B*A = 1 := Matrix.toLin'.injective
    ((Matrix.toLin'_mul ..).trans (hf.trans Matrix.toLin'_one.symm))
  have hm : B.map g * A.map g = 1 := by
    rw [← Matrix.map_mul,he,Matrix.map_one g (map_zero _) (map_one _)]
  change LinearIndependent L (A.map g).col
  apply Matrix.mulVec_injective_iff.mp
  intro u v huv
  have hp := congrArg (B.map g).mulVec huv
  simpa [Matrix.mulVec_mulVec,hm] using hp

theorem common {D F : Tab K r n} {s : Finset (Fin n)} :
    Common (convert g D) (convert g F) s ↔ Common D F s :=
  and_congr (preserves ..) (preserves ..)

theorem full {D F : Tab K r n} {s : Finset (Fin n)} :
    Basis (convert g D) (convert g F) s ↔ Basis D F s := by
  rw [basis_iff,basis_iff,common]

theorem correct (x : Input K r n) (y : Output r n) :
    Correct (convertInput g x) y ↔ Correct x y := by
  obtain ⟨o,a,b⟩ := y
  cases o <;> simp only [Correct,Solution,FreeBest,Largest,Best,convertInput,common,full]

end WLMI.Scalar
