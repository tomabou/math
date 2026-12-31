import Rank2.Forest.Raise
import Rank2.Forest.Guards

/-! Activation and exterior requests test only columns already
present at the current center. For an affine combination of two
columns the four pairings of those columns suffice. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Micro
open Internal Bundle Circuit Transfer Pencil Run Code Palette Duo

variable {K J T : Type} [Field K] {m d : ℕ} {i j r s : Fin m} {p : Line m}
    {P : Palette m J T K} {C : Mid m K} {a : Left m K} {b : Right m K}
    {z : Fin d → K} {t : Fin m → K} {c e : J} {B : Support m} {U : Tree B}

theorem probe_advance (P : Palette m J T K) (S : Mid m K) (c : J) :
    probe (P.moved S) c = moveR P.C S (probe P c) := rfl

def awaken (p : Line m) (c : J) (i j : Fin m) (w : Choice) : Request m J T :=
  ⟨i,j,w,entry p c⟩

theorem awakened (hd : 15 ≤ d) (hz : Function.Injective z)
    (hp : P.R p c = 0)
    (hv : ¬Vanishes (pickRow P.C p) P.C (probe P c) (pairMask i j) t) :
    ∃ w, Request.Success hd z P (awaken p c i j w) := by
  obtain ⟨w,S,hS,he⟩ := find_witness hd hz hv
  refine ⟨w,S,hS,?_⟩
  rw [awaken,entry_value]
  change moveR P.C S P.R p c ≠ 0
  rw [moveR,Matrix.add_apply,hp,zero_add]
  intro hf
  apply he
  apply (Frag.single_zero _).mp
  exact hf

def duo (P : Palette m J T K) (c e : J) : Matrix (Line m) Bool K :=
  P.R.submatrix id (fun f => if f then e else c)

def mix (v : K) : Matrix Bool Unit K := Matrix.of fun f _ => if f then v else 1

theorem duo_mix (P : Palette m J T K) (c e : J) (v : K) :
    duo P c e * mix v = probe P c + v • probe P e := by
  ext i j
  simp [duo,mix,Matrix.mul_apply,probe,mul_comm,add_comm]

theorem pair_test {v : K}
    (he : BadAt P.C (probe P c + v • probe P e) r j) :
    ∃ f g mode : Bool, (outward (if f then e else c) (if g then e else c) r j mode).value
      P.read ≠ 0 := by
  rw [←duo_mix] at he
  rcases he.actual with ⟨f,g,h⟩|⟨f,g,h⟩
  · exact ⟨f,g,false,by rw [outward_a]; exact h⟩
  · exact ⟨f,g,true,by rw [outward_b]; exact h⟩

def witness (c e : J) (i j s r : Fin m) (f g mode : Bool) (w : Choice) : Request m J T :=
  ⟨i,s,w,outward (if f then e else c) (if g then e else c) r j mode⟩

theorem exposure (hd : 15 ≤ d) (hz : Function.Injective z) {v : K}
    (he : Exposes U (probe P c + v • probe P e) P.C j i t) :
    ∃ s r, B s = true ∧ B r = true ∧ U.Side s r ∧
      ∃ f g mode w, Request.Success hd z P (witness c e i j s r f g mode w) := by
  obtain ⟨s,r,hs,hr,ht,hf⟩ := he.reached
  obtain ⟨a,S,hS,hb⟩ := hf.onGrid (inject hd hz) (by decide) (0 : Fin m → K)
  have hd' : BadAt (P.moved S).C
      (probe (P.moved S) c + v • probe (P.moved S) e) r j := by
    rw [probe_advance,probe_advance,moveR,moveR]
    rw [moveR,Matrix.mul_add,Matrix.mul_smul] at hb
    change BadAt (advance P.C S) _ r j
    rw [smul_add,add_add_add_comm]
    exact hb
  obtain ⟨f,g,mode,hu⟩ := pair_test hd'
  exact ⟨s,r,hs,hr,ht,f,g,mode,a ∘ axes i s,S,by
    change Resolves P.C (scales (offset hd z i s (a ∘ axes i s))) S
    rw [offset_delta]; exact hS,hu⟩

end Rank2.Forest.Micro
