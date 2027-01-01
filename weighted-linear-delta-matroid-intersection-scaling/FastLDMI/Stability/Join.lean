import FastLDMI.Stability.Paint

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Stability
open Polar Polar.Bundle
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P : Rep V K} {R N : Change V K} {h : V} {u v : H V → K}
  [Fintype I] [DecidableEq I] {g : V → I} {a : Heads g} {i j : I}

def cutOp (q : V → ℤ) (R : Change V K) := lead (price q) (price q) R

theorem join_detect {D : Changes g K} {T : Table.Tables g K} {l : ℤ}
    (child : ∀ i, (T i).Good (a i))
    (count : Preserves (fun _ => 1) (fun _ => 1) R)
    (fil : Preserves (Table.join g T).q (Table.join g T).q R)
    (keep : ∀ i S, (T i).offers S → Keeps (D i) S)
    (p : 0 < l) (ok : (((Table.join g T).act R).rise h l).Good h) :
    Detect (cutOp (Table.join g T).q R) h a D := by
  intro v n
  let R₀ := cutOp (Table.join g T).q R
  let t := Y h (R₀ *ᵥ v)
  have nt : t ≠ 0 := n
  obtain ⟨P,⟨J,j,b⟩,z⟩ := ok.full.tests t nt
  have u := Table.ordinary_join (fun i => (child i).toOrdinary)
  obtain ⟨Q,v₀,y,_,k⟩ := (u.act count fil).down j p b
  obtain ⟨S,s,c⟩ := u.unact y fil
  obtain ⟨F,f,d⟩ := Table.split_offers (fun i => (child i).toSafe) ⟨J,j,s⟩
  have test : Tests (R₀ * direct g F) h t := by
    rw [(d.map _).tests]
    exact (c.tests h t).mpr ((k t).mpr z)
  refine ⟨F,fun i => ⟨(child i).full.plane _ (f i),(child i).full.lines _ (f i)⟩,
    fun i => keep i _ (f i),fun x m l₀ pp => inj fil.leading.toIso ?_⟩
  rw [mulVec_zero]
  apply test _ (m.map R₀) l₀
  have pol : polar (R₀ *ᵥ x) (R₀ *ᵥ v) = 0 := (fil.leading.toIso.polar x v).trans pp
  rw [polar_eq (flat h)] at pol
  change X h (R₀ *ᵥ x) ⬝ᵥ t + X h (R₀ *ᵥ v) ⬝ᵥ Y h (R₀ *ᵥ x) = 0 at pol
  rw [show Y h (R₀ *ᵥ x) = 0 from l₀,dotProduct_zero,add_zero,dotProduct_comm] at pol
  exact pol

theorem cut_count {q : V → ℤ}
    (count : Preserves (fun _ => 1) (fun _ => 1) R) (fil : Preserves q q R) :
    Preserves (fun _ => 1) (fun _ => 1) (cutOp q R) := by
  refine ⟨fil.leading.toIso,?_⟩
  intro i j n
  apply count.filtered
  intro z; apply n
  simp only [cutOp,lead_apply,z,ite_self]

end
end FastLDMI.Stability
