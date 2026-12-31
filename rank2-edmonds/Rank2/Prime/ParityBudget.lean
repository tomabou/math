import Rank2.Prime.ParityProgram

/-! Uniform work and peak estimates, independent of the field and of the
bit bound. The additional work fits the same dense multiplication exponent. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Parity
open Polynomial Elim

variable {w t : ℕ → ℕ} {P : ℕ[X]} {C G n m : ℕ} {e : ℝ}

theorem ready (hw : SquareTable w C) (ht : GaussTable t G) (n m : ℕ) :
    let N := 2*extent n n m
    ∃ E : Gear n m, Ready E N (w N) (t N) (C*N) (G*(4*N)) := by
  let N := 2*extent n n m
  have hn : 0 < N := by unfold N extent; omega
  have hi : Fintype.card (Fin n) ≤ N := by simp [N,extent]; omega
  have hj : Fintype.card (Line m) ≤ N := by simp [N,extent]; omega
  obtain ⟨a,ha⟩ := hw N hn _ _ _ hi hj hj
  obtain ⟨b,hb⟩ := hw N hn _ _ _ hi hi hj
  obtain ⟨l,hl⟩ := hw N hn _ _ _ hj hi hi
  obtain ⟨r,hr⟩ := hw N hn _ _ _ hj hj hi
  obtain ⟨p,hp⟩ := ht N hn _ _ hi hi
  exact ⟨⟨⟨a,b,p⟩,l,r⟩,⟨hn,hi,hi,hj,ha,hb,hp⟩,hl,hr⟩

private structure Size where
  n : ℕ
  m : ℕ
  b : ℕ

theorem program_peak (C G : ℕ) (P : ℕ[X]) : ∃ Q : ℕ[X], ∀ n m b,
    let N := 2*extent n n m
    programH N (C*N) (G*(4*N)) b P ≤ Q.eval (n+n+m+b) := by
  let L := fun x : Size => x.n+x.n+x.m+x.b
  have hn : Poly L Size.n := Poly.basic fun _ => by unfold L;omega
  have hm : Poly L Size.m := Poly.basic fun _ => by unfold L;omega
  have hb : Poly L Size.b := Poly.basic fun _ => by unfold L;omega
  have hN := (Poly.const L 2).mul ((((Poly.const L 1).add hn).add hn).add hm)
  have hc := (Poly.const L C).mul hN
  have hg := (Poly.const L G).mul ((Poly.const L 4).mul hN)
  have hx := hb.add (Poly.const L 2)
  have hf := (hb.add (hN.product hc (hN.product hc hb hx) hb)).add (Poly.const L 3)
  have hi := hN.solve hg (hf.add (Poly.const L 2))
  have hh := hN.product hc (hN.product hc hx hi) hx
  have hs := Poly.eval P (hN.add ((hb.add hf).add (Poly.const L 2)))
  have ha := (hh.add hs).add (Poly.const L 2)
  obtain ⟨Q,hQ⟩ := (((Poly.const L 2).mul hb).add (Poly.const L 3)).add ha
  exact ⟨Q,fun n m b => hQ ⟨n,m,b⟩⟩

theorem budget (he : 2 < e) (hm : MM.Speed 1 1 1 e) :
    ∃ (D : ℝ) (Q : ℕ[X]), 0 < D ∧ ∀ n m : ℕ, ∃ (p : Primal.Post n n m) (v : ℕ),
      Primal.Quick.Appends law p v Q ∧
      (v:ℝ) ≤ D*(extent n n m:ℝ)^e := by
  obtain ⟨C,w,hw,hw'⟩ := table hm
  obtain ⟨G,A,t,hA,ht,ht'⟩ := gauss_table (speed_of_square he hm)
  obtain ⟨B,P,hB,hq⟩ := search he hm
  obtain ⟨Q,hQ⟩ := program_peak C G P
  refine ⟨(238+4*C+A+B)*(2:ℝ)^e,Q,by positivity,fun n m => ?_⟩
  let N := 2*extent n n m
  have hn : 0 < N := by unfold N extent;omega
  obtain ⟨E,hE⟩ := ready hw ht n m
  obtain ⟨q,k,hs,hk⟩ := hq m
  refine ⟨program E q,programW N (w N) (t N) k,?_,?_⟩
  · intro K _ _ g b a y x ha hx hr
    have hl : 2*width m ≤ 2*extent n n m := by unfold extent width;omega
    have hf := fun b => hs _ b hl
    obtain ⟨z,t',hz,hy⟩ := program_ok hE (by unfold extent;omega) hf ha hx hr
    exact ⟨z,t',hz.weaken le_rfl (hQ n m b),hy⟩
  · have hp : (N:ℝ)^e = (2:ℝ)^e * (extent n n m:ℝ)^e := by
      unfold N
      push_cast
      exact Real.mul_rpow (by norm_num) (by positivity)
    have hl : (width m : ℝ) ≤ (N:ℝ) := by
      exact_mod_cast (show width m ≤ N by unfold N extent width;omega)
    have hu := hk.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hl (by linarith)) hB.le)
    rw [mul_assoc (238 + _ + _ + _),← hp]
    unfold programW
    push_cast
    linarith only [hu,hw' N,ht' N,square_le hn he.le]

end Rank2.Parity

