import Rank2.OnlineLocal.Programmable
import Rank2.OnlineLocal.Kits

/-! Assemble one complete profile from the two station exponents and
a cubic warm routine. Only finitely many constants are chosen. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online Local Local.Improve
variable {δ : ℝ} {l C : ℕ}

namespace RunnerPlan
variable {f : Family} {a b : ℕ}

@[macro_inline] def Works.mono (r : Works f a b) (h : a ≤ l) (g : b ≤ C) : Works f l C :=
  fun d m p hd hm hp u =>
    let v := r d m p ((Nat.mul_le_mul_right _ h).trans hd) hm hp u
    v.mono (Nat.mul_le_mul_right _ g) (Nat.mul_le_mul_right _ g)

theorem Valid.mono {D : ℝ} {P : Polynomial ℕ} (r : Valid f δ a D P) (h : a ≤ l) :
    Valid f δ l D P :=
  fun d m p hd => r d m p ((Nat.mul_le_mul_right _ h).trans hd)

end RunnerPlan

theorem factory (hδ : 0 < δ)
    (st : ∀ η : ℝ, 0 < η → StationRun.Fast η)
    (hw : ∃ f c a, Online.Warm f (1/2) ∧ Nonempty (Online.Executes f c a)) :
    ∃ v a i l C, 2 ≤ i ∧ Profile.Valid v a δ i l ∧ Nonempty (Profile.Parts v l C) := by
  obtain ⟨i,hi⟩ := OnlineFast.radix_for hδ
  obtain ⟨A,P,hA,ha⟩ := OnlineFast.labels hi
  have hs := fun η (hη : 0 < η) => RunnerPlan.build hη (st η hη)
  obtain ⟨r,M,D,Q,Y,hD,hd,⟨rd⟩⟩ := hs (1/2) (by norm_num)
  obtain ⟨u,N,H,R,Z,hH,hh,⟨up⟩⟩ := hs δ hδ
  obtain ⟨f,b,q,⟨T,C,G,U,V,hf⟩,⟨bo⟩⟩ := Border.kits hw
  let l := 2*i+M+N+T
  let v : Profile := ⟨r,u,f⟩
  have hm : M ≤ l := by unfold l;omega
  have hn : N ≤ l := by unfold l;omega
  have ht : T ≤ l := by unfold l;omega
  refine ⟨v,⟨A,D,H,C,G,P,Q,R,U,V⟩,i,l,Y+Z+b+q,hi.min,
    ⟨⟨hA,hD,hH⟩,by unfold l;omega,ha,hd.mono hm,hh.mono hn,?_⟩,
    ⟨⟨rd.mono hm (by omega),up.mono hn (by omega),?_⟩⟩⟩
  · intro d m hg
    exact hf d m ((Nat.mul_le_mul_right _ ht).trans hg)
  intro d m
  exact (bo.resolve d m).mono (by omega) (by omega)

end Rank2.OnlineLocal
