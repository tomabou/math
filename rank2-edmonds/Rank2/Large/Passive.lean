import Rank2.Reach.Contract
import Rank2.Internal.Universal
import Rank2.Large.BlockAction

/-! Vanishing for arbitrary extensions, on any prescribed set of
variable blocks. Over the full label set this is the local test
predicate. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Matrix Transfer Pencil Finset

variable {m : ℕ} {K F I J U V : Type} [Field K] [Field F]
  {L : Matrix I (Line m) K} {C : Matrix (Line m) (Line m) K}
  {R : Matrix (Line m) J K} {S D : Finset (Fin m)}

def Within (S : Finset (Fin m)) (x : Fin m → K) := ∀ i ∉ S, x i = 0

def Passive (L : Matrix I (Line m) K) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (S : Finset (Fin m)) :=
  ∀ (F : Type) [Field F] (f : K →+* F) (x : Fin m → F) (M : Matrix (Line m) (Line m) F),
    Within S x → Resolves (C.map f) (scales x) M → L.map f * M * R.map f = 0

theorem disp_zero (s : Support m) :
    displacement s (0 : Fin m → K) = scales (generic s K) := by
  have he : scales (masked s (0 : Fin m → K)) = 0 := by
    ext i j; simp [scales,masked]
  rw [displacement,he,Matrix.map_zero _ (map_zero _),sub_zero]

theorem sub_pair (L : Matrix I (Line m) K) (C : Matrix (Line m) (Line m) K)
    (R : Matrix (Line m) J K) (i : I) (j : J) :
    L.submatrix (fun _ : Unit => i) id * C * R.submatrix id (fun _ : Unit => j) =
      (L*C*R).submatrix (fun _ : Unit => i) (fun _ : Unit => j) := by
  ext u v
  simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq]

theorem silent_specialize (h : Reach.Silent L C R) (f : K →+* F)
    (x : Fin m → F) {M : Matrix (Line m) (Line m) F}
    (hr : Resolves (C.map f) (scales x) M) :
    L.map f * M * R.map f = 0 := by
  ext i j
  let a := L.submatrix (fun _ : Unit => i) id
  let b := R.submatrix id (fun _ : Unit => j)
  have hp : Internal.Vanishes a C b (Support.all m) 0 := by
    unfold Internal.Vanishes a b
    rw [disp_zero,← Matrix.submatrix_map,← Matrix.submatrix_map,sub_pair]
    change (L.map (liftHom m K) * _ * R.map (liftHom m K)).submatrix _ _ = _
    unfold Reach.Silent at h
    dsimp only at h
    rw [h]
    rfl
  have hh := hp.test f x (by simp [Support.all]) hr
  unfold a b at hh
  rw [← Matrix.submatrix_map,← Matrix.submatrix_map,sub_pair] at hh
  exact congrFun (congrFun hh ()) ()

theorem passive_all : Passive L C R univ ↔ Reach.Silent L C R := by
  constructor
  · intro h
    have hs := displacement_regular C (Support.all m) 0
    rw [disp_zero] at hs
    exact h _ (liftHom m K) (generic (Support.all m) K) _ (by simp [Within]) (of_regular hs)
  · exact fun h _ _ f x _ _ hr => silent_specialize h f x hr

namespace Passive

theorem mono (h : Passive L C R S) (hs : D ⊆ S) : Passive L C R D :=
  fun F _ f x M hx => h F f x M (fun i hi => hx i (fun hd => hi (hs hd)))

theorem atPoint (h : Passive L C R S) {x : Fin m → K}
    {M : Matrix (Line m) (Line m) K}
    (hx : Within S x) (hr : Resolves C (scales x) M) : L*M*R = 0 :=
  h K (RingHom.id K) x M hx hr

theorem left [Fintype I] (h : Passive L C R S) (A : Matrix U I K) :
    Passive (A*L) C R S := by
  intro F _ f x M hx hr
  have he := h F f x M hx hr
  rw [Matrix.map_mul,Matrix.mul_assoc,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (L.map f)]
  rw [he,Matrix.mul_zero]

theorem right [Fintype J] (h : Passive L C R S) (A : Matrix J V K) :
    Passive L C (R*A) S := by
  intro F _ f x M hx hr
  rw [Matrix.map_mul,← Matrix.mul_assoc,h F f x M hx hr,Matrix.zero_mul]

end Passive
end Rank2.Large
