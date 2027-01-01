import FastLDMI.TS2.Border.Image

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global
noncomputable section
namespace Border

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K] {J : Finset V}
    {B Q : Matrix V V K} {f r z : V → K} {u : K}

open Launch Gauge Activation Current Recursive
variable {m : ℕ} {S : Chart (Nodes m) (Fin m) K}
    {α g : Labels m → K} {D : Finset (Fin m)} {G A : PairTable m K}

def probe (S : Chart (Nodes m) (Fin m) K) (α g : Labels m → K) :=
  (first S α).mat - Gauge.spoke (side m) (source g)

theorem profile (a : Alt S.mat) (α g : Labels m → K) :
    Alt (probe S α g) := (packet a α g).checked

theorem left (S : Chart (Nodes m) (Fin m) K) (α g : Labels m → K) (j : Labels m) :
    probe S α g (main m) (inr j) = (-α) j := by
  change (cut S.mat - Gauge.spoke (main m) (source α) -
    Gauge.spoke (side m) (source g)) _ _ = _
  rw [sub_apply,sub_apply,Gauge.apart _ (distinct _) (by simp [side]),
    atHead _ _ _ (no_fixed α _ rfl),sub_zero]
  simp [Launch.cut,main,mate,source]

theorem right (S : Chart (Nodes m) (Fin m) K) (α g : Labels m → K) (j : Labels m) :
    probe S α g (side m) (inr j) = (-g) j := by
  change (cut S.mat - Gauge.spoke (main m) (source α) -
    Gauge.spoke (side m) (source g)) _ _ = _
  rw [sub_apply,sub_apply,Gauge.apart _ (distinct _).symm (by simp [main]),
    atHead _ _ _ (no_fixed g _ rfl)]
  simp [Launch.cut,side,mate,source]

theorem middle (a : Alt S.mat) (α g : Labels m → K) :
    probe S α g (main m) (side m) = 0 := by
  have p := packet a α g
  rw [probe,sub_apply,atTail _ _ _ (no_fixed g _ rfl),p.alt.skew,p.idle]
  simp [source,main]

theorem center (S : Chart (Nodes m) (Fin m) K) (α g : Labels m → K) (i j : Labels m) :
    probe S α g (inr i) (inr j) = S.mat (inr i) (inr j) := by
  change (cut S.mat - Gauge.spoke (main m) (source α) -
    Gauge.spoke (side m) (source g)) _ _ = _
  rw [sub_apply,sub_apply,Gauge.apart _ (by simp [main]) (by simp [main]),
    Gauge.apart _ (by simp [side]) (by simp [side])]
  rcases i with i|i <;> rcases j with j|j <;> simp [Launch.cut,mate]

theorem accepted (a : Alt S.mat) (α g : Labels m → K) (D : Finset (Fin m)) :
    Offer (first S α) (main m) (side m) (source g) (axes ∅ D) ↔
      KernelTest (Matrix.submatrix S.mat inr inr) (D.disjSum D) α g := by
  have y : (first S α).paired id (axes ∅ D) := (Arbor.paired S _).mpr ⟨D,rfl⟩
  have d : Disjoint (axes (∅ : Finset (Nodes m)) D) {main m,side m} := by
    simp [disjoint_insert_right,main,side,axes]
  have e : Duo (D.disjSum D) inr (main m) (side m) :=
    ⟨fun _ _ _ _ h => Sum.inr.inj h,distinct _,fun _ _ => Sum.inr_ne_inl,fun _ _ => Sum.inr_ne_inl⟩
  have z : axes (∅ : Finset (Nodes m)) D = (D.disjSum D).image inr := by
    ext i;rcases i with i|i <;> simp [axes]
  rw [Offer,and_iff_right y,symmDiff_eq_union d,z,
    ← change (B:=Matrix.submatrix S.mat inr inr) (f:=α) (r:=g)]
  exact e.transport (profile a α g) (middle a α g)
    (fun _ _ => left S α g _) (fun _ _ => right S α g _)
    (fun i _ j _ => (center S α g i j).trans (neg_neg _).symm)

end Border

end
end FastLDMI.TS2
