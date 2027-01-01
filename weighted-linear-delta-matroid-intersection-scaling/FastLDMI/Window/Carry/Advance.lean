import FastLDMI.Window.Carry.Basic

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Motion Conform Canopy
noncomputable section
namespace Carry
open Patch Foil MM
open Gain (full)
open Arms.Dag (steps)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {E F J t : Finset V} {m σ : V → V} {owner : V → Option V} {q : V → ℤ}
  {l u θ c : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e d : ℕ}
  {C R T : V → Prop} {a : V → Twig V K} {p p' : Twig V K}
  {D δ δ' : Decision V K} {order : List V} {b₀ : Bed V K} {κ : ℕ} {π : Foil.Plate V K} {ρ : V → V → MM.Result K}

variable (z₀ : Tier.Move P Y x L D u θ) (v₀ : contains (full D) f)
include z₀ v₀

theorem alone (a : waiting x.m D f i ≠ 0) :
    i ∈ full D ∧ D.group i = x.m i := by
  have t : x.m i ∉ Motor.consumed x.m D := by
    intro c; exact a (by simp [waiting,part,c])
  have y : i ∈ full D := v₀ (by simpa [waiting,part,t] using a)
  have r : ¬Many x D (D.group i) := by
    intro p
    exact t (Motor.mem_consumed.mpr ⟨z₀.old_fixed _,by rw [z₀.stable]; exact Motor.joins_iff.mpr p⟩)
  have b : rename x D i = D.group i := if_pos (Gain.mem_full.mp y)
  have h : rename x D (D.group i) = D.group i := by
    rw [← b,z₀.fixed]
  have e := (z₀.old_region h (.inl r)).2
  exact ⟨y,Eq.symm ((congrFun e i).mpr b)⟩

theorem kept : contains (full D) (after x.m D f) := by
  intro i h
  by_contra p
  have y : waiting x.m D f i = 0 := by simp [waiting,part,zeroed v₀ p]
  exact h (by simp [after,y,blank z₀ p])

theorem carry :
    D.forward * (pending x.m (waiting x.m D f)).forward =
      (pending (move P.mate x D u).m (after x.m D f)).forward := by
  have w (i : V) (p : (pending x.m (waiting x.m D f)).rate i ≠ 0) :
      D.rate ((pending x.m (waiting x.m D f)).group i) = 0 := by
    have e := (alone z₀ v₀ (i:=i) (by intro a; exact p (by simp [Decision.rate,pending,a]))).2
    simp [Decision.rate,pending,← e,z₀.consistent i]
  rw [fusion w,Decision.forward]
  congr 1
  ext i j
  by_cases e : j ∈ full D
  · have h := Gain.no_open z₀ e
    by_cases a : waiting x.m D f j = 0
    · by_cases k : D.group j = j <;> simp [pending,Decision.mix,Decision.rate,after,a,h,k]
    have b := (alone z₀ v₀ a).2
    by_cases k : x.m j = j <;> simp [pending,Decision.mix,Decision.rate,after,h,b,k,ite_add_ite]
  have a : waiting x.m D f j = 0 := by simp [waiting,part,zeroed v₀ e]
  have g := blank z₀ e
  have q : after x.m D f j = 0 := zeroed (kept z₀ v₀) e
  simp only [Decision.mix,add_apply,of_apply,g,ite_self]
  simp [Decision.rate,pending,a,q]

end Carry

end
end FastLDMI.Gliding
