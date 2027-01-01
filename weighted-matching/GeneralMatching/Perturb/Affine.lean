import GeneralMatching.Update.Result

/-! 二成分の量に対する、有限被覆の各部分での一次式。 -/
namespace GM.Param
open Finset
open Directed (Weight)
noncomputable section

variable {T : Type} {S U : Set T} {s : T → ℝ} {f g : T → Money} {F : Tree}
  {gph : Ends} {i e : ℕ} {p : T → ℕ → Money}

def Affine (s : T → ℝ) (U : Set T) (f : T → Money) :=
  LinearOn s U (fun u => ofLex (f u))

def FixedSign (U : Set T) (f : T → Money) :=
  Fixed U (fun u => sign (ofLex (f u)))

namespace Affine
theorem const (s : T → ℝ) (U : Set T) (a : Money) : Affine s U (fun _ => a) :=
  LinearOn.const .. 

theorem mono (h : Affine s S f) (sub : U ⊆ S) : Affine s U f := LinearOn.mono h sub

theorem congr (h : Affine s S f) (eq : ∀ u ∈ S, g u = f u) :
    Affine s S g := LinearOn.congr h (fun u hu => congrArg ofLex (eq u hu))

theorem add (h : Affine s S f) (k : Affine s S g) : Affine s S (fun u => f u + g u) :=
  LinearOn.add h k

theorem sub (h : Affine s S f) (k : Affine s S g) : Affine s S (fun u => f u - g u) :=
  LinearOn.sub h k

theorem sum {I : Nodes} {f : ℕ → T → Money} (h : ∀ i ∈ I, Affine s S (f i)) :
    Affine s S (fun u => ∑ i ∈ I, f i u) := by
  apply LinearOn.congr
    (LinearOn.sum (f:=fun i u => ofLex (f i u)) (fun i hi => h i hi))
  intro u _
  apply toLex.injective
  rw [lex_sum]
  simp

theorem height (h : ∀ i ∈ F.I, Affine s S (fun u => p u i)) (i : ℕ) :
    Affine s S (fun u => F.height (p u) i) :=
  sum (I:=F.anc i) (f:=fun j u => p u j) (fun _ hj => h _ (Tree.mem_anc.mp hj).1)

theorem charge (h : ∀ i ∈ F.I, Affine s S (fun u => p u i)) (g : Ends) (e : ℕ) :
    Affine s S (fun u => GM.charge F g (p u) e) := by
  refine sum (I:=F.I) (f:=fun i u => if Crosses g (F.D i) e then p u i else 0)
    (fun i hi => ?_)
  by_cases a : Crosses g (F.D i) e
  · simp only [if_pos a]; exact h _ hi
  · simp only [if_neg a]; exact const ..

end Affine

theorem FixedSign.pos (h : FixedSign S f) {u v} (hu : u ∈ S) (hv : v ∈ S) :
    0 < f u ↔ 0 < f v := Fixed.positive (f:=fun u => ofLex (f u)) h hu hv

theorem FixedSign.eq_zero (h : FixedSign S f) {u v} (hu : u ∈ S) (hv : v ∈ S) :
    f u = 0 ↔ f v = 0 := Fixed.zero (f:=fun u => ofLex (f u)) h hu hv

theorem affine_signs {I : Nodes} {f : ℕ → T → Money} (h : ∀ i ∈ I, Affine s S (f i)) :
    Cover S (2*I.card+1) (fun U => ∀ i ∈ I, FixedSign U (f i)) :=
  signs (z:=fun i u => ofLex (f i u)) h

theorem Affine.max_zero (h : Affine s S f) (fix : FixedSign S f) (ne : S.Nonempty) :
    Affine s S (fun u => max 0 (f u)) := by
  obtain ⟨u,hu⟩ := ne
  by_cases t : 0 < f u
  · exact h.congr fun _ hv => max_eq_right ((fix.pos hu hv).mp t).le
  · exact (Affine.const _ _ 0).congr fun _ hv => max_eq_left
      (not_lt.mp (fun a => t ((fix.pos hu hv).mpr a)))

theorem Affine.min (h : Affine s S f) (k : Affine s S g)
    (fix : FixedSign S (fun u => f u-g u)) (ne : S.Nonempty) :
    Affine s S (fun u => min (f u) (g u)) := by
  obtain ⟨u,hu⟩ := ne
  by_cases t : 0 < f u-g u
  · exact k.congr fun _ hv => min_eq_right (sub_pos.mp ((fix.pos hu hv).mp t)).le
  · exact h.congr fun _ hv => min_eq_left
      (sub_nonpos.mp (not_lt.mp (fun a => t ((fix.pos hu hv).mpr a))))

end
end GM.Param
