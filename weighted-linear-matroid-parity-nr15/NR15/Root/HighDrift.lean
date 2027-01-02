import NR15.Root.HighExtension

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 NR53.Branched Finset NR15.Tier NR15.Tier.Market NR15.Digit NR15.Flag.Aux.Epoch
open scoped Classical

namespace Spacing
variable {I J K : Type} [Fintype J] [Nonempty J]
    {d : Gap I} {place : J → I} {site : J → K} {grant : K → ℕ}
    {next : Gap J} {score : I → ℕ} {tag : I → K} {i j : I} {x y k : J} {m : ℕ} {w : ℤ}

def body (d : Gap I) (place : J → I) (site : J → K) (grant : K → ℕ)
    (next : Gap J) : Gap I :=
  Gap.sup (chart d place site grant next) (fun _ _ => (Set.finite_range _).bddAbove)

local notation "W" => body d place site grant next
local notation "V" => chart d place site grant next

theorem contract (i j : I) : (W).val i j ≤ d.val i j := by
  apply Gap.upper
  intro k
  have l : V k i - V k j ≤ d.val i j := ordinary i j k
  have r : V k j - V k i ≤ d.val j i := ordinary j i k
  have := d.symm i j
  rw [abs_eq_max_neg];omega

variable (q : Spacing d place site grant next)
include q

theorem land (a : d.val (place x) i ≤ grant (site x)) (b : d.val (place y) j ≤ grant (site y)) :
    (W).val i j = next.val x y := by
  apply le_antisymm
  · apply Gap.upper
    intro k
    rw [q.locate a,q.locate b,abs_eq_max_neg]
    have := next.tri k x y
    have := next.tri k y x
    have := next.symm x y
    omega
  have h : |V x i - V x j| ≤ (W).val i j :=
    Gap.single (fun _ _ => (Set.finite_range _).bddAbove) i j x
  rw [q.locate a,q.locate b,next.self,abs_eq_max_neg] at h
  omega

theorem arrival (x y : J) : (W).val (place x) (place y) = next.val x y :=
  q.land (by rw [d.self];simp) (by rw [d.self];simp)

theorem one (a : d.val (place x) i + m ≤ grant (site x)) (l : (m:ℤ) ≤ w)
    (e : d.val i j ≤ w) : (W).val i j + m ≤ w := by
  rw [← le_sub_iff_add_le]
  apply Gap.upper
  intro k
  rw [q.locate (x:=x) (by omega)]
  exact le_sub_iff_add_le.mpr (q.incoming a j k l e)

variable (p : Signal d place site grant score tag)
include p

theorem match_tag (e : 0 < score i) (f : 0 < score j) (a : tag i = tag j) :
    (W).val i j = 0 := by
  obtain ⟨x,u,v⟩ := p.find i e
  obtain ⟨y,r,s⟩ := p.find j f
  exact (q.land (i:=i) (j:=j) (x:=x) (y:=y) (by omega) (by omega)).trans
    (q.same _ _ (u.symm.trans (a.trans r)))

theorem different (e : 0 < score i) (f : 0 < score j) (a : tag i ≠ tag j) :
    (W).val i j + score i + score j ≤ d.val i j := by
  obtain ⟨x,u,v⟩ := p.find i e
  obtain ⟨y,r,s⟩ := p.find j f
  rw [q.land (i:=i) (j:=j) (x:=x) (y:=y) (by omega) (by omega)]
  rw [u,r] at a
  have := q.enough _ _ a
  have := d.tri (place x) i (place y)
  have t := d.tri i j (place y)
  rw [d.symm j (place y)] at t
  omega

def lamp (q : Spacing d place site grant next) (p : Signal d place site grant score tag) :
    Halo I K := ⟨W,score,tag,fun _ _ => q.match_tag p⟩

theorem allowance (b : ℕ) (a : Link d score i j w) : (q.lamp p).toll b i j ≤ w := by
  simp only [Halo.toll,Halo.rem,lamp]
  have h := a.bound
  have := a.left
  have := a.right
  by_cases e : 0 < score i
  · by_cases f : 0 < score j
    · by_cases z : tag i = tag j
      · erw [ite_eq_left z,q.match_tag p e f z,abs_eq_max_neg]
        omega
      erw [ite_eq_right z]
      have := q.different p e f z
      omega
    obtain ⟨x,_,u⟩ := p.find i e
    have v := q.one u (by omega) h
    rw [abs_eq_max_neg]
    by_cases g : tag i = tag j <;> simp only [g,ite_true,ite_false] <;> omega
  by_cases f : 0 < score j
  · obtain ⟨x,_,u⟩ := p.find j f
    have v := q.one u (by omega) a.reverse.bound
    rw [(W).symm] at v
    rw [abs_eq_max_neg]
    by_cases g : tag i = tag j <;> simp only [g,ite_true,ite_false] <;> omega
  have v : (W).val i j ≤ d.val i j := contract .. 
  rw [abs_eq_max_neg]
  by_cases g : tag i = tag j <;> simp only [g,ite_true,ite_false] <;> omega

end Spacing
end NR15.Root.High
