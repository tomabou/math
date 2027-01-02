import NR15.Flag.GateStar
import NR15.Flag.Stages

/-! Vanishing after physical test by test is equivalent to vanishing
of the comparison polynomial. The order estimate therefore applies
to each supported set in a real retirement. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F I N C H E J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {u : I → Probe F (N → F)} {l : List I} {j : J} {e : E} {n : ℕ}
  {s : Setting o stem v u E J} {A : Wedge.Form F (N → F)}

def responseAt (s : Setting o stem v u E J) (A : Wedge.Form F (N → F))
    (e : E) (j : J) (a : Choice o) :=
  s.row e (Heavy.update A s.start s.hub (used stem v a) (s.column j))

namespace NeutralFree
variable (g : s.NeutralFree A)
local notation "U" => Family.circuit (build g)

theorem degree (b : Order.Low ((U).result e j) n)
    (a : Choice o) (v : a.val.card < n) : s.responseAt A e j a = 0 := by
  obtain ⟨l,x,m,h,y⟩ := s.side.launch s.order s.nodup s.all a
  have r := (build g).low e j m b v
  unfold responseAt used
  rw [← y]
  exact (channel h A s.tx s.hy (s.tz _) (s.aw _)).symm.trans r

theorem vanish (b : ∀ a, s.responseAt A e j a = 0) : (U).result e j = 0 := by
  rw [(build g).result]
  unfold bracket
  apply Dead.result _ (by simp)
  apply dead
  intro l u _
  obtain ⟨q,a,_,w⟩ := Side.extract (s:=s.side) s.nodup u
  have h := b a
  unfold responseAt used at h
  rw [← w] at h
  exact (channel q A s.tx s.hy (s.tz _) (s.aw _)).trans h

theorem value : (U).value e j = MvPolynomial.C (s.row e (s.column j)) := by
  rw [(build g).value]
  simp [build,table,matrixOf,augment,s.tz,s.aw]

theorem good {S : Set E} (b : ∀ e ∈ S, ∀ a, s.responseAt A e j a = 0)
    (h : ∃ e ∈ S, s.row e (s.column j) ≠ 0) : (U).Good j S := by
  obtain ⟨e,y,w⟩ := h
  refine ⟨fun f z => g.vanish (b f z),e,y,?_⟩
  rw [g.value]
  exact fun z => w (MvPolynomial.C_injective _ _ (z.trans (map_zero _).symm))

end NeutralFree
end NR15.Flag.Pf.Tag.Setting

