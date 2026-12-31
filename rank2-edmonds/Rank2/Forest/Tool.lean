import Rank2.Forest.Desk
import Rank2.Merge.Kit

/-! Uniform rectangular products and elimination for strip movement.
The work scales with the long side and the current strip width. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Palette Run

structure Tool (m s : ℕ) (J : Type) where
  sq : MM.Product (Line s) (Line s) (Line s)
  tall : MM.Product (Line m) (Line s) (Line s)
  wide : MM.Product (Line s) (East m J) (Line s)
  inv : Elim.Solve (Line s) (Line s)

variable {m s M N w H G : ℕ} {J : Type} [Fintype J] {ε : ℝ}

structure Works (p : Tool m s J) (M N w H G : ℕ) : Prop where
  pos : 0 < N
  le : N ≤ M
  width : Fintype.card (Line s) ≤ N
  west : Fintype.card (Line m) ≤ M
  east : Fintype.card (East m J) ≤ M
  sq : MM.Valid p.sq w H
  tall : MM.Valid p.tall w H
  wide : MM.Valid p.wide w H
  inv : Elim.Gauss p.inv w (4*N) G

def ToolSpeed (ε : ℝ) :=
  ∃ (c d : ℕ) (D : ℝ), 0 < D ∧
    ∀ (m s M N : ℕ) (J : Type) [Fintype J], 0 < N → N ≤ M →
    Fintype.card (Line s) ≤ N → Fintype.card (East m J) ≤ M →
      ∃ (p : Tool m s J) (w : ℕ), Works p M N w (c*N) (d*(4*N)) ∧
        (w:ℝ) ≤ D*M*(N:ℝ)^(5/4+ε)

theorem tool_speed (hε : 0 < ε) : ToolSpeed ε := by
  obtain ⟨C,D,hD,hf⟩ := MM.skinny hε
  obtain ⟨G,V,hV,hg⟩ := Elim.speed_of_square (by linarith) (MM.square hε)
  refine ⟨C,G,D+D+D+V,by positivity,?_⟩
  intro m s M N J _ hn hl he ht
  have hs : Fintype.card (Line m) ≤ M := by
    unfold East at ht
    rw [Fintype.card_sum] at ht
    omega
  obtain ⟨a,_,v,ha,_,h₁⟩ := hf N M hn hl _ _ _ (he.trans hl) he he
  obtain ⟨b,_,w,hb,_,h₂⟩ := hf N M hn hl _ _ _ hs he he
  obtain ⟨_,t,u,_,ht',h₃⟩ := hf N M hn hl _ _ _ ht he he
  obtain ⟨q,r,hq,h₄⟩ := hg N hn _ _ he he
  refine ⟨⟨a,b,t,q⟩,v+w+u+r,⟨hn,hl,he,hs,ht,ha.weaken (by omega) le_rfl,
    hb.weaken (by omega) le_rfl,ht'.weaken (by omega) le_rfl,?_⟩,?_⟩
  · intro K _ _ g h A hA
    obtain ⟨k,Y,hy,hh⟩ := hq K g h A hA
    exact ⟨k,Y,hy.weaken (by omega) le_rfl,hh⟩
  · have hv : (r:ℝ) ≤ V*M*(N:ℝ)^(5/4+ε) := by
      rw [show 9/4+ε = 1+(5/4+ε) by ring,Real.rpow_add (by positivity),Real.rpow_one,
        ← mul_assoc] at h₄
      exact h₄.trans (by gcongr)
    push_cast
    linarith only [h₁,h₂,h₃,hv]

def factorH (M N H G h : ℕ) := prodH M H h (Merge.displaceH M N H G h)
def movedH (M N H G h : ℕ) := h + prodH M H (factorH M N H G h) h + 3
def jumpH (M N H G h : ℕ) := h + factorH M N H G h + movedH M N H G h
def entryH (M N H G h : ℕ) := N * (factorH M N H G h + h + 5) + 5

open Polynomial
theorem jump_height (c d : ℕ) :
    ∃ P : ℕ[X], ∀ h M N, N ≤ M →
      jumpH M N (c*N) (d*(4*N)) h + entryH M N (c*N) (d*(4*N)) h ≤ P.eval (h+M) := by
  let L := fun i : Merge.Sizes => i.h+i.M
  have hh : Poly L Merge.Sizes.h := Poly.basic fun _ => by unfold L; omega
  have hm : Poly L Merge.Sizes.M := Poly.basic fun _ => by unfold L; omega
  have hn : Poly L Merge.Sizes.N := hm.mono Merge.Sizes.le
  have hb := (Poly.const L c).mul hn
  have hg := (Poly.const L d).mul ((Poly.const L 4).mul hn)
  have h₃ := Poly.const L 3
  have h₅ := Poly.const L 5
  have hx := (hh.add hh).add h₃
  have hv := hn.solve hg (((Poly.const L 2).add (hm.product hb hh hx)).add h₃)
  have hl := hm.product hb hh (hm.product hb hx hv)
  have hj := (hh.add (hm.product hb hl hh)).add h₃
  have he := (hn.mul ((hl.add hh).add h₅)).add h₅
  obtain ⟨P,hP⟩ := (((hh.add hl).add hj).add he)
  exact ⟨P,fun h M N le => hP ⟨M,N,h,le⟩⟩

end Rank2.Forest.Circuit
