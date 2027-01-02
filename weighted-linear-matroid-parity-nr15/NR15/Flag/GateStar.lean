import NR15.Flag.SideWord
import NR15.Tier.Best

/-! The flag comparison associated to one heavy star. Its hypotheses
are the ordinary vacuum conditions for side choices and for choices
including the heavy star. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F I N C H E J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {u : I → Probe F (N → F)} {l : List I}
  {t : List H} {r : List C} {m : ℕ}

structure Setting (o : C → H) (stem : H → N) (v : C → N → F)
    (u : I → Probe F (N → F)) (E J : Type) where
  side : Side o stem v u
  order : List H
  nodup : order.Nodup
  all : ∀ i, i ∈ order
  x : I
  y : I
  test : E → I
  arm : J → I
  start : Dual F (N → F)
  hub : N
  row : E → Dual F (N → F)
  column : J → N → F
  tx : u x = (0,start)
  hy : u y = (axis F hub,0)
  tz : ∀ e, u (test e) = (0,row e)
  aw : ∀ j, u (arm j) = (column j,0)

namespace Setting
variable (s : Setting o stem v u E J)

def names := s.order.map s.side.raw
def used (stem : H → N) (v : C → N → F) (a : Choice o) := product (letter o stem v) a

def marked (j : J) (a : Choice o) :=
  gen F (axis F s.hub) * gen F (s.column j) * used (stem:=stem) (v:=v) a

structure NeutralFree (A : Wedge.Form F (N → F)) : Prop where
  light : Heavy.cleared A o stem v
  heavy : ∀ j a, vac (A.C (s.marked j a)) = 0
  possible : ∃ a : Choice o, Heavy.slope A s.start s.hub (used stem v a) ≠ 0

variable {s} {A : Wedge.Form F (N → F)}

theorem withArm (j : J) (a : Choice o)
    (w : word F (Prod.fst ∘ u) l = used stem v a) :
    word F (Prod.fst ∘ u) (l++[s.y,s.arm j]) = s.marked j a := by
  rw [word_append,word,word,word,mul_one,Function.comp_apply,Function.comp_apply,
    s.hy,s.aw,pair_shift,w]
  rfl

theorem includeArm (m : plain u l) (j : J) :
    plain u (l++[s.y,s.arm j]) := by
  intro i h
  rcases List.mem_append.mp h with h|h
  · exact m i h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> simp [s.hy,s.aw]

def build (g : s.NeutralFree A) : Family (table A u) s.names E J where
  x := s.x
  y := s.y
  test := s.test
  arm := s.arm
  skew := skew_table _ _
  quiet := by
    intro l h e
    obtain ⟨q,a,z,w⟩ := Side.extract (s:=s.side) s.nodup h
    rw [q.vacuum A,w]
    exact g.light a (mt z.mpr e)
  noPair := by
    intro j l h
    obtain ⟨q,a,_,w⟩ := Side.extract (s:=s.side) s.nodup h
    rw [(includeArm (s:=s) q j).vacuum A,withArm (s:=s) j a w]
    exact g.heavy j a
  hit := by
    obtain ⟨a,z⟩ := g.possible
    obtain ⟨l,e,b,q,w⟩ := s.side.launch s.order s.nodup s.all a
    refine ⟨l,_,e,b,?_⟩
    rw [slope q A s.tx s.hy,w]
    exact z

end Setting
end NR15.Flag.Pf.Tag
