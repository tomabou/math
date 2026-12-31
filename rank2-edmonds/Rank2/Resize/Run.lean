import Rank2.RightBasis.Bound
import Rank2.UniformPre.Verified

/-!
The only call to the inner algorithm has dimensions (4d,4d,d),
where d=min(m,np). All other computations, including the scheduling
of linear algebra, have their generation costs in the run.
-/
set_option autoImplicit false
namespace Rank2.Resize
open UniformMM Run Pencil Polynomial RightBasis
open UniformPre (Reduced)
open Synth (Answers)
variable {n p m b C w : ℕ} {K : Type} [Field K] {g : Gauge K}
    {a : Data n p m K} {B : Config} {D E s : ℝ} {full : Bool}

abbrev Kernel (K : Type) := ∀ d : ℕ, Reduced d K → Run (ℕ × Support d)

def run [DecidableEq K] (B : Config) (h : K → ℕ) (a : Data n p m K) (f : Kernel K) :
    Run (ℕ × Support m) :=
  RightBasis.run B h a (fun d x => UniformPre.finish B h x (f d))

structure Valid (B : Config) (C : ℕ) (D E s : ℝ) : Prop where
  two : 2 < s
  pos : 0 < D
  pos' : 0 < E
  square : UniformMM.Solves B C 1 1 1 s
  pivots : UniformElim.Solves B C D s
  pre : UniformPre.Solves B C E s

theorem valid (hs : 2 < s) (hh : UniformMM.Solves B C 1 1 1 s) :
    ∃ D E, Valid B C D E s := by
  obtain ⟨D,hD,he⟩ := UniformElim.of_square hs hh
  obtain ⟨E,hE,hp⟩ := UniformPre.of_square hs hh
  exact ⟨D,E,hs,hD,hE,hh,he,hp⟩


theorem bounded (g : Gauge K) (a : Data n p m K) : ∃ b, InputBound g b a := by
  have l {I J : Type} [Fintype I] [Fintype J] (M : Matrix I J K) :
      ∃ b, Small g b M :=
    ⟨Finset.univ.sup fun i => Finset.univ.sup fun j => height g (M i j),
      fun i j => (Finset.le_sup (s:=Finset.univ) (f:=fun t => height g (M i t))
        (Finset.mem_univ j)).trans (Finset.le_sup (f:=fun r => Finset.univ.sup fun j => height g (M r j))
            (Finset.mem_univ i))⟩
  obtain ⟨x,hx⟩ := l (base a)
  obtain ⟨y,hy⟩ := l (u a)
  obtain ⟨z,hz⟩ := l (v a)
  exact ⟨x+y+z,hx.mono (by omega),hy.mono (by omega),hz.mono (by omega)⟩

noncomputable def fee (D E s : ℝ) (n p m : ℕ) :=
  ⌊E*(extent n p (size n p m):ℝ)^s⌋₊ + 20 + overhead D s n p m

end Rank2.Resize

